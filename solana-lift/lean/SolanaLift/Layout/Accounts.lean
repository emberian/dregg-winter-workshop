-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Places
import Svm.Proof.AccountRules

/-!
# The two account tables of one instruction

While a program runs over regions, an account's data is its region, and the table has it when the runtime looks. Over the one buffer the table has the data as it was, until the runtime reads the buffer. So the tables of the two
runs differ in the data of the accounts that the program may change (`L`), and in how much the transaction's accounts are said to have grown by.

`Pair L T T'`: that is all in which they differ, and the growth that is counted is that of the accounts (`count`). `Pair.data`: when today's runtime gives an account the length that the program says, the older one takes over the
bytes from its buffer, and the two have the same account. `Pair.lamports` and `Pair.owner` are the other two things that a program may say of an account.
-/

namespace SolanaLift.Layout
open Svm SolanaLift.Refine SolanaLift.Path

set_option autoImplicit false

/-- What the regions' accounts have, by a table. -/
def tableSum (instr : InstrInfo) (regions : Array RegionDesc) (T : TxnCtx) : Nat :=
  (regions.toList.map fun d => match d.account with | some j => (acctOf T instr j).data.size | none => d.regionSz).sum

/-- The accounts are the same, but for the data of those in `L`. -/
structure Tables (L : Nat → Prop) (T T' : TxnCtx) : Prop where
  keys : T.keys = T'.keys
  returnData : T.returnData = T'.returnData
  stack : T.stack = T'.stack
  trace : T.trace = T'.trace
  current : T.currentIdx = T'.currentIdx
  datas : T.txnInstrData = T'.txnInstrData
  size : T.accounts.size = T'.accounts.size
  acct : ∀ (k : Nat) (a a' : Account), T.accounts[k]? = some a → T'.accounts[k]? = some a' → a.lamports = a'.lamports ∧ a.owner = a'.owner ∧ a.executable = a'.executable ∧ (¬ L k → a.data = a'.data)

/-- **The tables of the two runs**: `T` over the one buffer, `T'` over regions. -/
structure Pair (lag : Nat) (instr : InstrInfo) (regions : Array RegionDesc) (L : Nat → Prop) (T T' : TxnCtx) : Prop where
  same : Tables L T T'
  /-- Of the instruction's accounts only those are in `L` that the program may change. -/
  own : ∀ j, j < instr.accounts.size → Fresh instr j → L (idxOf instr j) → T'.canDataBeChanged instr j = .ok ()
  /-- The older runtime is behind by `lag` in what it counts, all of it from accounts of the programs that wait. -/
  count : T.resizeDelta - tableSum instr regions T + lag = T'.resizeDelta - tableSum instr regions T'
  grown : ∀ j, j < instr.accounts.size → Fresh instr j → (acctOf T instr j).data.size ≤ (acctOf T' instr j).data.size
  cap : T'.resizeDelta ≤ maxAccountDataAllocsPerTxn
  there : ∀ j, j < instr.accounts.size → Fresh instr j → ∃ a, T'.accounts[idxOf instr j]? = some a

section
variable {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {lag : Nat} {L : Nat → Prop} {T T' T₀ : TxnCtx}

/-- What the instruction names, and what its regions are: found once, when it starts. -/
structure Known (T₀ : TxnCtx) (instr : InstrInfo) (regions : Array RegionDesc) (metas : Array AccMeta) : Prop where
  table : Table T₀ instr instr.accounts.size regions metas
  /-- The transaction has no more accounts than a byte can say. -/
  few : ∀ j, j < instr.accounts.size → idxOf instr j < 256

theorem fresh_one {i j : Nat} (few : ∀ j, j < instr.accounts.size → idxOf instr j < 256) (hi : i < instr.accounts.size) (hj : j < instr.accounts.size) (fi : Fresh instr i) (fj : Fresh instr j) (e : idxOf instr i = idxOf instr j) : i = j := by
  have key : ∀ {i j : Nat}, i < j → j < instr.accounts.size → Fresh instr j → idxOf instr i = idxOf instr j → False := fun {i j} lt hj fj e => by
    unfold Fresh Serialize.duplicateOf at fj
    rw [List.findIdx?_eq_none_iff] at fj
    have hi : i < instr.accounts.size := by omega
    have m : instr.accounts.getD i default ∈ instr.accounts.toList.take j := by
      rw [List.mem_take_iff_getElem]
      exact ⟨i, by simp; omega, by simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]⟩
    have := fj _ m
    simp only [Serialize.indexByte, beq_eq_false_iff_ne, ne_eq] at this
    exact this (congrArg (Fin.ofNat 256) e)
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (key h hj fj e).elim
  · exact h
  · exact (key h hi fi e.symm).elim

theorem get_acct {j : Nat} {a : Account} (h : T.accounts[idxOf instr j]? = some a) : acctOf T instr j = a := by simp only [acctOf, h, Option.getD_some]

theorem instrAcct_eq {j : Nat} (hj : j < instr.accounts.size) : T.instrAcct? instr j = (T.accounts[idxOf instr j]?).map (idxOf instr j, ·) := by
  simp only [TxnCtx.instrAcct?, Array.getElem?_eq_getElem hj, Option.bind_some, idxOf, Array.getD_eq_getD_getElem?, Option.getD_some]

theorem set_get {k : Nat} {a b : Account} (h : T.accounts[k]? = some a) (k' : Nat) : (T.setAccount k b).accounts[k']? = if k = k' then some b else T.accounts[k']? := by
  have := (Array.getElem?_eq_some_iff.1 h).1
  simp only [TxnCtx.setAccount, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, this, ite_true]

theorem sum_le {α : Type} {f g : α → Nat} : ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have := h x (List.mem_cons_self ..)
    have := sum_le l fun y m => h y (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, List.sum_cons]; omega

theorem sum_set_nat : ∀ (l : List Nat) (k x y : Nat), l[k]? = some x → (l.set k y).sum + x = l.sum + y
  | [], _, _, _, h => by cases h
  | a :: l, 0, x, y, h => by cases h; simp only [List.set_cons_zero, List.sum_cons]; omega
  | a :: l, k + 1, x, y, h => by
    have := sum_set_nat l k x y (by simpa using h)
    simp only [List.set_cons_succ, List.sum_cons]; omega

/-- What the regions' accounts have, when one has other data. -/
theorem sum_acct (K : Known T₀ instr regions metas) {j : Nat} (hj : j < instr.accounts.size) (f : Fresh instr j) {T₂ : TxnCtx} {a a₂ : Account} (h : T.accounts[idxOf instr j]? = some a) (h₂ : T₂.accounts[idxOf instr j]? = some a₂)
    (rest : ∀ k, k ≠ idxOf instr j → T₂.accounts[k]? = T.accounts[k]?) : tableSum instr regions T₂ + a.data.size = tableSum instr regions T + a₂.data.size := by
  obtain ⟨m, hd, d, p, -⟩ := K.table.placed j hj f
  have hk := (Array.getElem?_eq_some_iff.1 p.data).1
  have g : regions.toList.map (fun d => match d.account with | some j => (acctOf T₂ instr j).data.size | none => d.regionSz) =
      (regions.toList.map fun d => match d.account with | some j => (acctOf T instr j).data.size | none => d.regionSz).set (m + 1) a₂.data.size := by
    apply List.ext_getElem? fun k => ?_
    rw [List.getElem?_set]
    simp only [List.getElem?_map, Array.getElem?_toList, List.length_map, Array.length_toList]
    split
    · rename_i e; subst e
      rw [p.data]
      simp only [Option.map_some, p.dataOf.2.1, get_acct h₂]
    · rename_i ne
      cases hx : regions[k]? with
      | none => rfl
      | some x =>
        simp only [Option.map_some, Option.some.injEq]
        cases hc : x.account with
        | none => rfl
        | some i =>
          dsimp only
          rcases K.table.of_ k x hx with y | ⟨i', m', h', hi', fi', ek, p', -⟩
          · rw [y.2.1] at hc; cases hc
          · have : i' = i := by have := p'.dataOf.2.1; rw [hc] at this; exact (Option.some.inj this).symm
            subst this
            have ne' : idxOf instr i' ≠ idxOf instr j := fun e => by
              have := fresh_one K.few hi' hj fi' f e
              subst this
              exact ne (K.table.one _ _ _ _ _ p.data hx p.dataOf.2.1 hc)
            simp only [acctOf, rest _ ne']
  unfold tableSum
  rw [g]
  exact sum_set_nat _ _ _ _ (by simp only [List.getElem?_map, Array.getElem?_toList, p.data, Option.map_some, p.dataOf.2.1, get_acct h])

theorem Tables.get (h : Tables L T T') {k : Nat} {a' : Account} (e : T'.accounts[k]? = some a') : ∃ a, T.accounts[k]? = some a := by
  have := (Array.getElem?_eq_some_iff.1 e).1
  exact ⟨_, Array.getElem?_eq_getElem (by rw [h.size]; exact this)⟩

/-- Whether the program `p` may change what an account `x` has, if its owner is `o`. -/
def verdict (x : InstrAccount) (o : Pubkey) : Option Pubkey → Except InstrError Unit
  | some p => if !x.isWritable then .error .readonlyDataModified else if o ≠ p then .error .externalAccountDataModified else .ok ()
  | none => if !x.isWritable then .error .readonlyDataModified else .error .externalAccountDataModified

theorem change_eq {j : Nat} (hj : j < instr.accounts.size) {a : Account} (e : T.accounts[idxOf instr j]? = some a) : T.canDataBeChanged instr j = verdict instr.accounts[j] a.owner (T.programKey? instr) := by
  have ix : idxOf instr j = instr.accounts[j].indexInTxn := by simp [idxOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]
  simp only [TxnCtx.canDataBeChanged, TxnCtx.instrAccount?, Array.getElem?_eq_getElem hj, Option.bind_some, ← ix, e]
  cases T.programKey? instr <;> rfl

theorem owned_eq {j : Nat} (hj : j < instr.accounts.size) {a : Account} (e : T.accounts[idxOf instr j]? = some a) : T.isOwnedByCurrentProgram instr j = match T.programKey? instr with | some k => decide (a.owner = k) | none => false := by
  simp only [TxnCtx.isOwnedByCurrentProgram, instrAcct_eq hj, e, Option.map_some]
  cases T.programKey? instr <;> rfl

theorem Tables.program (h : Tables L T T') : T.programKey? instr = T'.programKey? instr := by simp only [TxnCtx.programKey?, h.keys]

/-- Whether the program may change an account's data is the same in both. -/
theorem Tables.change (h : Tables L T T') {j : Nat} (hj : j < instr.accounts.size) (there : ∃ a, T'.accounts[idxOf instr j]? = some a) : T.canDataBeChanged instr j = T'.canDataBeChanged instr j := by
  obtain ⟨a', e'⟩ := there
  obtain ⟨a, e⟩ := h.get e'
  rw [change_eq hj e, change_eq hj e', h.program, (h.acct _ _ _ e e').2.1]

theorem Tables.owned (h : Tables L T T') {j : Nat} (hj : j < instr.accounts.size) (there : ∃ a, T'.accounts[idxOf instr j]? = some a) : T.isOwnedByCurrentProgram instr j = T'.isOwnedByCurrentProgram instr j := by
  obtain ⟨a', e'⟩ := there
  obtain ⟨a, e⟩ := h.get e'
  rw [owned_eq hj e, owned_eq hj e', h.program, (h.acct _ _ _ e e').2.1]

/-- The same is done to one account of both. -/
theorem Tables.set (h : Tables L T T') {k : Nat} {a a' b b' : Account} (e : T.accounts[k]? = some a) (e' : T'.accounts[k]? = some a') (d d' : Int) (s : b.lamports = b'.lamports ∧ b.owner = b'.owner ∧ b.executable = b'.executable ∧ (¬ L k → b.data = b'.data)) :
    Tables L ({ T with resizeDelta := d }.setAccount k b) ({ T' with resizeDelta := d' }.setAccount k b') := by
  refine ⟨h.keys, h.returnData, h.stack, h.trace, h.current, h.datas, by simp [TxnCtx.setAccount, h.size], fun i x x' hx hx' => ?_⟩
  have g : ({ T with resizeDelta := d }.setAccount k b).accounts[i]? = _ := set_get (T := { T with resizeDelta := d }) e i
  have g' : ({ T' with resizeDelta := d' }.setAccount k b').accounts[i]? = _ := set_get (T := { T' with resizeDelta := d' }) e' i
  rw [g] at hx; rw [g'] at hx'
  split at hx
  · rw [ite_eq_left ‹_›] at hx'
    cases hx; cases hx'; rename_i c; subst c; exact s
  · rw [ite_eq_right ‹_›] at hx'
    exact h.acct i x x' hx hx'

theorem Tables.weaken {L' : Nat → Prop} (h : Tables L T T') (w : ∀ k a a', T.accounts[k]? = some a → T'.accounts[k]? = some a' → L k → L' k ∨ a.data = a'.data) : Tables L' T T' :=
  ⟨h.keys, h.returnData, h.stack, h.trace, h.current, h.datas, h.size, fun k a a' e e' => by
    obtain ⟨h1, h2, h3, h4⟩ := h.acct k a a' e e'
    refine ⟨h1, h2, h3, fun n => ?_⟩
    by_cases c : L k
    · exact (w k a a' e e' c).resolve_left n
    · exact h4 c⟩

theorem change_set {k : Nat} {a b : Account} (h : T.accounts[k]? = some a) (d : Int) (o : b.owner = a.owner) {j : Nat} (hj : j < instr.accounts.size) (there : ∃ x, T.accounts[idxOf instr j]? = some x) :
    ({ T with resizeDelta := d }.setAccount k b).canDataBeChanged instr j = T.canDataBeChanged instr j := by
  obtain ⟨x, hx⟩ := there
  have g : ({ T with resizeDelta := d }.setAccount k b).accounts[idxOf instr j]? = _ := set_get (T := { T with resizeDelta := d }) h _
  by_cases c : k = idxOf instr j
  · subst c
    rw [ite_eq_left rfl] at g
    rw [hx] at h; cases h
    rw [change_eq hj g, change_eq hj hx, o]; rfl
  · rw [ite_eq_right c] at g
    rw [change_eq hj (g.trans hx), change_eq hj hx]; rfl

theorem change_other {k : Nat} {a b : Account} (h : T.accounts[k]? = some a) {j : Nat} (hj : j < instr.accounts.size) (ne : k ≠ idxOf instr j) : (T.setAccount k b).canDataBeChanged instr j = T.canDataBeChanged instr j := by
  have ix : idxOf instr j = instr.accounts[j].indexInTxn := by simp [idxOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]
  simp only [TxnCtx.canDataBeChanged, TxnCtx.instrAccount?, Array.getElem?_eq_getElem hj, Option.bind_some, ← ix]
  rw [set_get h, ite_eq_right ne]; rfl

/-! ## Three things that a program says of an account -/

/-- **Its lamports.** -/
theorem Pair.lamports (K : Known T₀ instr regions metas) (P : Pair lag instr regions L T T') {j : Nat} (hj : j < instr.accounts.size) {a' : Account} (e' : T'.accounts[idxOf instr j]? = some a') (n : Nat) :
    (∀ x, T'.setLamports instr j n = .error x → T.setLamports instr j n = .error x) ∧ ∀ T₂', T'.setLamports instr j n = .ok T₂' → ∃ T₂, T.setLamports instr j n = .ok T₂ ∧ Pair lag instr regions L T₂ T₂' ∧
      (∀ k, k ≠ idxOf instr j → T₂'.accounts[k]? = T'.accounts[k]? ∧ T₂.accounts[k]? = T.accounts[k]?) ∧ T₂'.accounts[idxOf instr j]? = some { a' with lamports := n } := by
  obtain ⟨a, e⟩ := P.same.get e'
  obtain ⟨h1, h2, h3, h4⟩ := P.same.acct _ _ _ e e'
  have ow := P.same.owned hj ⟨a', e'⟩
  simp only [TxnCtx.setLamports, instrAcct_eq hj, e, e', Option.map_some, ow, h1]
  split
  · exact ⟨fun _ h => h, fun _ h => by cases h⟩
  · split
    · exact ⟨fun _ h => h, fun _ h => by cases h⟩
    · split
      · rename_i c
        refine ⟨fun _ h => (by cases h), fun T₂' h => ?_⟩
        cases h
        exact ⟨T, rfl, P, fun _ _ => ⟨rfl, rfl⟩, by rw [e', ← c]⟩
      · refine ⟨fun _ h => (by cases h), fun T₂' h => ?_⟩
        cases h
        have k1 : T.setAccount (idxOf instr j) { a with lamports := n } = { T with resizeDelta := T.resizeDelta }.setAccount (idxOf instr j) { a with lamports := n } := rfl
        have sz : ∀ {T : TxnCtx} {a : Account}, T.accounts[idxOf instr j]? = some a → ∀ i, (acctOf (T.setAccount (idxOf instr j) { a with lamports := n }) instr i).data.size = (acctOf T instr i).data.size := fun {T a} e i => by
          simp only [acctOf]
          rw [set_get e]
          split
          · rename_i c; rw [← c, e]; rfl
          · rfl
        have sm : ∀ {T : TxnCtx} {a : Account}, T.accounts[idxOf instr j]? = some a → tableSum instr regions (T.setAccount (idxOf instr j) { a with lamports := n }) = tableSum instr regions T := fun {T a} e => by
          unfold tableSum; congr 1; refine List.map_congr_left fun d _ => ?_
          cases d.account with
          | none => rfl
          | some i => exact sz e i
        refine ⟨_, rfl, ⟨P.same.set e e' _ _ ⟨rfl, h2, h3, h4⟩, fun i hi f l => ?_, ?_, fun i hi f => ?_, P.cap, fun i hi f => ?_⟩, fun k ne => ?_, ?_⟩
        · rw [show T'.setAccount (idxOf instr j) { a' with lamports := n } = { T' with resizeDelta := T'.resizeDelta }.setAccount (idxOf instr j) { a' with lamports := n } from rfl, change_set (b := { a' with lamports := n }) e' _ rfl hi (P.there i hi f)]; exact P.own i hi f l
        · rw [sm e, sm e']; exact P.count
        · rw [sz e, sz e']; exact P.grown i hi f
        · rw [set_get e']; split
          · exact ⟨_, rfl⟩
          · exact P.there i hi f
        · exact ⟨by rw [set_get e', ite_eq_right (Ne.symm ne)], by rw [set_get e, ite_eq_right (Ne.symm ne)]⟩
        · rw [set_get e', ite_eq_left rfl]

/-- The first `n` bytes, and zeros where there are none. -/
def sized (d : ByteArray) (n : Nat) : ByteArray := d.extract 0 n ++ Bytes.zeros (n - d.size)

theorem sized_size (d : ByteArray) (n : Nat) : (sized d n).size = n := by simp only [sized, ByteArray.size_append, ByteArray.size_extract, zeros_size]; omega
theorem sized_self (d : ByteArray) : sized d d.size = d := by
  unfold sized
  rw [Nat.sub_self, ByteArray.extract_zero_size]
  exact ByteArray.append_empty

/-- What the older runtime does with the bytes that it finds in its buffer. -/
def takeOver (T : TxnCtx) (instr : InstrInfo) (j : Nat) (x : ByteArray) : Except InstrError TxnCtx :=
  match T.canDataBeResized instr j x.size with
  | .ok () => T.setDataFromSlice instr j x
  | .error e => match T.instrAcct? instr j with
    | some (_, a) => if a.data ≠ x then .error e else .ok T
    | none => .error e

/-- What today's does: the account has its data, and gets the length that the program says. -/
def measure_ (T : TxnCtx) (instr : InstrInfo) (j n : Nat) : Except InstrError TxnCtx :=
  match T.instrAcct? instr j with
  | some (_, a) => if a.data.size ≠ n then T.setDataLength instr j n else .ok T
  | none => .error .missingAccount

/-- **Its data.** The program leaves `n` bytes, which over regions are the account's own, cut off there or with zeros after them. When today's runtime takes them, the older one does, and the two have the same account then. When it does
not, the older one does not either, unless the transaction's accounts have grown as much as they may. -/
theorem Pair.data (K : Known T₀ instr regions metas) (P : Pair lag instr regions L T T') {j : Nat} (hj : j < instr.accounts.size) (f : Fresh instr j) {a' : Account} (e' : T'.accounts[idxOf instr j]? = some a') {n : Nat}
    (small : n ≤ maxPermittedDataLength) :
    (∀ x, measure_ T' instr j n = .error x → x = .maxAccountsDataAllocationsExceeded ∨ takeOver T instr j (sized a'.data n) = .error x) ∧
    ∀ T₂', measure_ T' instr j n = .ok T₂' → ∃ T₂, takeOver T instr j (sized a'.data n) = .ok T₂ ∧ Pair lag instr regions (fun k => L k ∧ k ≠ idxOf instr j) T₂ T₂' ∧
      (∀ k, k ≠ idxOf instr j → T₂'.accounts[k]? = T'.accounts[k]? ∧ T₂.accounts[k]? = T.accounts[k]?) ∧ T₂'.accounts[idxOf instr j]? = some { a' with data := sized a'.data n } := by
  obtain ⟨a, e⟩ := P.same.get e'
  obtain ⟨h1, h2, h3, h4⟩ := P.same.acct _ _ _ e e'
  have ch := P.same.change hj ⟨a', e'⟩
  have sm := sized_size a'.data n
  have sizes := P.grown j hj f
  rw [get_acct e, get_acct e'] at sizes
  have one : ∀ {T₂ : TxnCtx} {b : Account}, (∀ k, k ≠ idxOf instr j → T₂.accounts[k]? = T.accounts[k]?) → T₂.accounts[idxOf instr j]? = some b → tableSum instr regions T₂ + a.data.size = tableSum instr regions T + b.data.size := fun r h => sum_acct K hj f e h r
  have one' : ∀ {T₂ : TxnCtx} {b : Account}, (∀ k, k ≠ idxOf instr j → T₂.accounts[k]? = T'.accounts[k]?) → T₂.accounts[idxOf instr j]? = some b → tableSum instr regions T₂ + a'.data.size = tableSum instr regions T' + b.data.size := fun r h => sum_acct K hj f e' h r
  have sums : tableSum instr regions T + a'.data.size ≤ tableSum instr regions T' + a.data.size := by
    -- Each of the others is no longer in `T` than in `T'`.
    have := one (T₂ := T.setAccount (idxOf instr j) a') (b := a') (fun k ne => by rw [set_get e, ite_eq_right (Ne.symm ne)]) (by rw [set_get e, ite_eq_left rfl])
    have le : tableSum instr regions (T.setAccount (idxOf instr j) a') ≤ tableSum instr regions T' := by
      refine sum_le _ fun x hx => ?_
      cases hc : x.account with
      | none => exact Nat.le_refl _
      | some i =>
        dsimp only
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx
        rw [Array.getElem?_toList] at hk
        rcases K.table.of_ k x hk with y | ⟨i', m', h', hi', fi', ek, p', -⟩
        · rw [y.2.1] at hc; cases hc
        · have : i' = i := by have := p'.dataOf.2.1; rw [hc] at this; exact (Option.some.inj this).symm
          subst this
          by_cases c : idxOf instr j = idxOf instr i'
          · rw [get_acct (j := i') (a := a') (by rw [set_get e, ite_eq_left c]), get_acct (j := i') (a := a') (by rw [← c]; exact e')]; exact Nat.le_refl _
          · have g := P.grown i' hi' fi'
            simp only [acctOf] at g ⊢
            rw [set_get e, ite_eq_right c]; exact g
    omega
  have cnt := P.count
  have cp := P.cap
  have wk : ∀ k x x', T.accounts[k]? = some x → T'.accounts[k]? = some x' → L k → (L k ∧ k ≠ idxOf instr j) ∨ x.data = x'.data ∨ k = idxOf instr j := fun k _ _ _ _ l => by
    by_cases c : k = idxOf instr j
    · exact .inr (.inr c)
    · exact .inl ⟨l, c⟩
  -- Both get the same data.
  have both : ∀ (T₂' : TxnCtx), T'.canDataBeChanged instr j = .ok () → T₂' = { T' with resizeDelta := T'.resizeDelta + ((n : Int) - a'.data.size) }.setAccount (idxOf instr j) { a' with data := sized a'.data n } →
      T'.resizeDelta + ((n : Int) - a'.data.size) ≤ maxAccountDataAllocsPerTxn → ∃ T₂, takeOver T instr j (sized a'.data n) = .ok T₂ ∧ Pair lag instr regions (fun k => L k ∧ k ≠ idxOf instr j) T₂ T₂' ∧
      (∀ k, k ≠ idxOf instr j → T₂'.accounts[k]? = T'.accounts[k]? ∧ T₂.accounts[k]? = T.accounts[k]?) ∧ T₂'.accounts[idxOf instr j]? = some { a' with data := sized a'.data n } := by
    rintro T₂' ok rfl lim
    have rs : T.canDataBeResized instr j (sized a'.data n).size = .ok () := by
      simp only [TxnCtx.canDataBeResized, instrAcct_eq hj, e, Option.map_some, sm, ch, ok]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have g : ∀ i, ({ T with resizeDelta := T.resizeDelta + ((n : Int) - a.data.size) }.setAccount (idxOf instr j) { a with data := sized a'.data n }).accounts[i]? = _ := fun i => set_get (T := { T with resizeDelta := _ }) e i
    have g' : ∀ i, ({ T' with resizeDelta := T'.resizeDelta + ((n : Int) - a'.data.size) }.setAccount (idxOf instr j) { a' with data := sized a'.data n }).accounts[i]? = _ := fun i => set_get (T := { T' with resizeDelta := _ }) e' i
    have s1 := one (T₂ := { T with resizeDelta := T.resizeDelta + ((n : Int) - a.data.size) }.setAccount (idxOf instr j) { a with data := sized a'.data n }) (fun k ne => by rw [g, ite_eq_right (Ne.symm ne)]) (by rw [g, ite_eq_left rfl])
    have s2 := one' (T₂ := { T' with resizeDelta := T'.resizeDelta + ((n : Int) - a'.data.size) }.setAccount (idxOf instr j) { a' with data := sized a'.data n }) (fun k ne => by rw [g', ite_eq_right (Ne.symm ne)]) (by rw [g', ite_eq_left rfl])
    dsimp only at s1 s2
    rw [sm] at s1 s2
    refine ⟨{ T with resizeDelta := T.resizeDelta + ((n : Int) - a.data.size) }.setAccount (idxOf instr j) { a with data := sized a'.data n }, ?_, ⟨?_, fun i hi f' l => ?_, ?_, fun i hi f' => ?_, lim, fun i hi f' => ?_⟩, fun k ne => ⟨by rw [g', ite_eq_right (Ne.symm ne)], by rw [g, ite_eq_right (Ne.symm ne)]⟩, by rw [g', ite_eq_left rfl]⟩
    · unfold takeOver
      rw [rs]
      rw [sm] at rs
      simp only [TxnCtx.setDataFromSlice, sm, rs, instrAcct_eq hj, e, Option.map_some]
      rfl
    · refine (P.same.set (b := { a with data := sized a'.data n }) (b' := { a' with data := sized a'.data n }) e e' _ _ ⟨h1, h2, h3, fun _ => rfl⟩).weaken fun k x x' hx hx' l => ?_
      by_cases c : k = idxOf instr j
      · subst c
        rw [g, ite_eq_left rfl] at hx; rw [g', ite_eq_left rfl] at hx'
        cases hx; cases hx'; exact .inr rfl
      · exact .inl ⟨l, c⟩
    · rw [change_set (b := { a' with data := sized a'.data n }) e' _ rfl hi (P.there i hi f')]; exact P.own i hi f' l.1
    · show T.resizeDelta + _ - _ + (lag : Int) = T'.resizeDelta + _ - _
      omega
    · simp only [acctOf, g, g']
      split
      · exact Nat.le_refl _
      · exact P.grown i hi f'
    · rw [g']; split
      · exact ⟨_, rfl⟩
      · exact P.there i hi f'
  have still : T'.canDataBeChanged instr j ≠ .ok () → a.data = a'.data := fun no => h4 fun l => no (P.own j hj f l)
  have lim : T.resizeDelta + ((n : Int) - a.data.size) ≤ T'.resizeDelta + ((n : Int) - a'.data.size) := by omega
  simp only [measure_, instrAcct_eq hj, e', Option.map_some]
  by_cases c : a'.data.size = n
  · rw [ite_eq_right (by simpa using c)]
    have se : sized a'.data n = a'.data := by rw [← c]; exact sized_self _
    refine ⟨fun x h => (by cases h), fun T₂' h => ?_⟩
    cases h
    cases hv : T'.canDataBeChanged instr j with
    | ok u =>
      refine both T' hv ?_ (by omega)
      rw [se, c, Int.sub_self, Int.add_zero]
      have : T'.accounts.set! (idxOf instr j) a' = T'.accounts := by
        apply Array.ext_getElem?; intro i
        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        split
        · rename_i c'; subst c'; rw [ite_eq_left (Array.getElem?_eq_some_iff.1 e').1, e']
        · rfl
      show T' = { T' with accounts := T'.accounts.set! (idxOf instr j) a' }
      rw [this]
    | error x =>
      have d := still (by rw [hv]; exact fun h => by cases h)
      refine ⟨T, ?_, ⟨P.same.weaken fun k y y' hy hy' l => ?_, fun i hi f' l => P.own i hi f' l.1, P.count, P.grown, P.cap, P.there⟩, fun _ _ => ⟨rfl, rfl⟩, by rw [e', se]⟩
      · have rs : T.canDataBeResized instr j (sized a'.data n).size = .error x := by
          simp only [TxnCtx.canDataBeResized, instrAcct_eq hj, e, Option.map_some, sm, ch, hv]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        unfold takeOver
        rw [rs]
        simp only [instrAcct_eq hj, e, Option.map_some, se, d, ne_eq, not_true, ite_false]
      · by_cases c' : k = idxOf instr j
        · subst c'; rw [e] at hy; rw [e'] at hy'; cases hy; cases hy'; exact .inr d
        · exact .inl ⟨l, c'⟩
  · rw [ite_eq_left (by simpa using c)]
    simp only [TxnCtx.setDataLength, TxnCtx.canDataBeResized, instrAcct_eq hj, e', Option.map_some]
    rw [ite_eq_right (by omega)]
    by_cases big : T'.resizeDelta + ((n : Int) - a'.data.size) > maxAccountDataAllocsPerTxn
    · rw [ite_eq_left big]
      exact ⟨fun x h => by cases h; exact .inl rfl, fun _ h => by cases h⟩
    · rw [ite_eq_right big]
      cases hv : T'.canDataBeChanged instr j with
      | ok u =>
        refine ⟨fun x h => ?_, fun T₂' h => both T₂' hv ?_ (by omega)⟩
        · change (if a'.data.size = n then Except.ok T' else _) = _ at h
          rw [ite_eq_right c] at h; cases h
        · change (if a'.data.size = n then Except.ok T' else _) = _ at h
          rw [ite_eq_right c] at h; cases h; rfl
      | error x =>
        refine ⟨fun y h => .inr ?_, fun _ h => by cases h⟩
        cases h
        have d := still (by rw [hv]; exact fun h => by cases h)
        have rs : T.canDataBeResized instr j (sized a'.data n).size = .error x := by
          simp only [TxnCtx.canDataBeResized, instrAcct_eq hj, e, Option.map_some, sm, ch, hv]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        unfold takeOver
        rw [rs]
        simp only [instrAcct_eq hj, e, Option.map_some]
        rw [ite_eq_left fun q => c (by have := congrArg ByteArray.size q; rw [sm, d] at this; exact this)]

/-- **Its owner**, once its data is the same in both. -/
theorem Pair.owner (P : Pair lag instr regions L T T') {j : Nat} (hj : j < instr.accounts.size) {a' : Account} (e' : T'.accounts[idxOf instr j]? = some a') (nl : ¬ L (idxOf instr j)) (o : Pubkey) :
    (∀ x, T'.setOwner instr j o = .error x → T.setOwner instr j o = .error x) ∧ ∀ T₂', T'.setOwner instr j o = .ok T₂' → ∃ T₂, T.setOwner instr j o = .ok T₂ ∧ Pair lag instr regions L T₂ T₂' ∧
      (∀ k, k ≠ idxOf instr j → T₂'.accounts[k]? = T'.accounts[k]? ∧ T₂.accounts[k]? = T.accounts[k]?) ∧ T₂'.accounts[idxOf instr j]? = some { a' with owner := o } := by
  obtain ⟨a, e⟩ := P.same.get e'
  obtain ⟨h1, h2, h3, h4⟩ := P.same.acct _ _ _ e e'
  have d := h4 nl
  have ow := P.same.owned hj ⟨a', e'⟩
  simp only [TxnCtx.setOwner, instrAcct_eq hj, e, e', Option.map_some, ow, h2, d]
  split
  · exact ⟨fun _ h => h, fun _ h => by cases h⟩
  · split
    · exact ⟨fun _ h => h, fun _ h => by cases h⟩
    · split
      · exact ⟨fun _ h => h, fun _ h => by cases h⟩
      · split
        · rename_i c
          refine ⟨fun _ h => (by cases h), fun T₂' h => ?_⟩
          cases h
          exact ⟨T, rfl, P, fun _ _ => ⟨rfl, rfl⟩, by rw [e', ← c]⟩
        · refine ⟨fun _ h => (by cases h), fun T₂' h => ?_⟩
          cases h
          have sz : ∀ {T : TxnCtx} {a : Account}, T.accounts[idxOf instr j]? = some a → ∀ i, (acctOf (T.setAccount (idxOf instr j) { a with owner := o }) instr i).data.size = (acctOf T instr i).data.size := fun {T a} e i => by
            simp only [acctOf]
            rw [set_get e]
            split
            · rename_i c; rw [← c, e]; rfl
            · rfl
          have sm : ∀ {T : TxnCtx} {a : Account}, T.accounts[idxOf instr j]? = some a → tableSum instr regions (T.setAccount (idxOf instr j) { a with owner := o }) = tableSum instr regions T := fun {T a} e => by
            unfold tableSum; congr 1; refine List.map_congr_left fun d _ => ?_
            cases d.account with
            | none => rfl
            | some i => exact sz e i
          refine ⟨T.setAccount (idxOf instr j) { a with owner := o }, by rw [← d]; rfl, ⟨P.same.set (b := { a with owner := o }) (b' := { a' with owner := o }) e e' _ _ ⟨h1, rfl, h3, h4⟩, fun i hi f l => ?_, ?_, fun i hi f => ?_, P.cap, fun i hi f => ?_⟩, fun k ne => ?_, ?_⟩
          · rw [change_other e' hi fun c => nl (c ▸ l)]; exact P.own i hi f l
          · rw [sm e, sm e']; exact P.count
          · rw [sz e, sz e']; exact P.grown i hi f
          · rw [set_get e']; split
            · exact ⟨_, rfl⟩
            · exact P.there i hi f
          · exact ⟨by rw [set_get e', ite_eq_right (Ne.symm ne)], by rw [set_get e, ite_eq_right (Ne.symm ne)]⟩
          · rw [set_get e', ite_eq_left rfl]

end

/-! ## What becomes of today's accounts -/

/-- The same transaction, but for what its accounts have. -/
structure Kin (T U : TxnCtx) : Prop where
  keys : U.keys = T.keys
  current : U.currentIdx = T.currentIdx
  size : U.accounts.size = T.accounts.size

theorem Kin.refl (T : TxnCtx) : Kin T T := ⟨rfl, rfl, rfl⟩
theorem Kin.trans {T U V : TxnCtx} (h : Kin T U) (g : Kin U V) : Kin T V := ⟨g.keys.trans h.keys, g.current.trans h.current, g.size.trans h.size⟩
theorem Kin.program {T U : TxnCtx} (h : Kin T U) (instr : InstrInfo) : U.programKey? instr = T.programKey? instr := by simp only [TxnCtx.programKey?, h.keys]

/-- A place of the instruction that may be written names the account `k`. -/
def Writes (instr : InstrInfo) (k : Nat) : Prop := ∃ j, j < instr.accounts.size ∧ TxnCtx.isWritableIdx instr j = true ∧ idxOf instr j = k

/-- **What the program `prog` may make of an account** `x`: only its owner changes its data or its owner, where it may be written (`w`), and nobody makes it longer than an account may be. -/
structure Tame (prog : Option Pubkey) (w : Prop) (x y : Account) : Prop where
  flag : y.executable = x.executable
  size : y.data.size = x.data.size ∨ y.data.size ≤ maxPermittedDataLength
  owned : (y.data = x.data ∧ y.owner = x.owner) ∨ (prog = some x.owner ∧ w)

theorem Tame.refl (prog : Option Pubkey) (w : Prop) (x : Account) : Tame prog w x x := ⟨rfl, .inl rfl, .inl ⟨rfl, rfl⟩⟩
theorem Tame.trans {prog : Option Pubkey} {w : Prop} {x y z : Account} (h : Tame prog w x y) (g : Tame prog w y z) : Tame prog w x z :=
  ⟨g.flag.trans h.flag, by rcases g.size with a | a; rcases h.size with b | b; exact .inl (a.trans b); exact .inr (by omega); exact .inr a, by
    rcases h.owned with ⟨a, b⟩ | a
    · rcases g.owned with ⟨c, d⟩ | c
      · exact .inl ⟨c.trans a, d.trans b⟩
      · exact .inr ⟨by rw [c.1, b], c.2⟩
    · exact .inr a⟩

theorem owned_key {instr : InstrInfo} {T : TxnCtx} {j : Nat} {x : Account} (hj : j < instr.accounts.size) (e : T.accounts[idxOf instr j]? = some x) (h : T.isOwnedByCurrentProgram instr j = true) : T.programKey? instr = some x.owner := by
  rw [owned_eq hj e] at h
  cases hk : T.programKey? instr with
  | none => rw [hk] at h; cases h
  | some k => rw [hk] at h; simp only [decide_eq_true_eq] at h; rw [h]

theorem kin_set (T : TxnCtx) (k : Nat) (x : Account) : Kin T (T.setAccount k x) := ⟨rfl, rfl, by simp [TxnCtx.setAccount]⟩

theorem lamports_kin {instr : InstrInfo} {T U : TxnCtx} {j n : Nat} {x : Account} (hj : j < instr.accounts.size) (e : T.accounts[idxOf instr j]? = some x) (h : T.setLamports instr j n = .ok U) : Kin T U := by
  rw [(TxnCtx.setLamports_ok (idx := idxOf instr j) (a := x) (by rw [instrAcct_eq hj, e]; rfl) h).2.2]
  split
  · exact .refl T
  · exact kin_set _ _ _

theorem length_kin {instr : InstrInfo} {T U : TxnCtx} {j n : Nat} {x : Account} (hj : j < instr.accounts.size) (e : T.accounts[idxOf instr j]? = some x) (h : T.setDataLength instr j n = .ok U) : Kin T U ∧ T.programKey? instr = some x.owner ∧ Writes instr (idxOf instr j) := by
  refine ⟨?_, owned_key hj e (TxnCtx.setDataLength_ok h).2.2, j, hj, (TxnCtx.setDataLength_ok h).2.1, rfl⟩
  unfold TxnCtx.setDataLength at h
  cases hr : T.canDataBeResized instr j n with
  | error e => simp [hr, bind, Except.bind] at h
  | ok u =>
    simp only [hr, instrAcct_eq hj, e, Option.map_some, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h; exact .refl T
    · cases h; exact ⟨rfl, rfl, by simp [TxnCtx.setAccount]⟩

theorem owner_kin {instr : InstrInfo} {T U : TxnCtx} {j : Nat} {o : Pubkey} {x : Account} (hj : j < instr.accounts.size) (e : T.accounts[idxOf instr j]? = some x) (h : T.setOwner instr j o = .ok U) : Kin T U ∧ T.programKey? instr = some x.owner ∧ Writes instr (idxOf instr j) := by
  have ia : T.instrAcct? instr j = some (idxOf instr j, x) := by rw [instrAcct_eq hj, e]; rfl
  refine ⟨?_, owned_key hj e (TxnCtx.setOwner_ok ia h).1, j, hj, (TxnCtx.setOwner_ok ia h).2.1, rfl⟩
  unfold TxnCtx.setOwner at h
  simp only [ia, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
    | (simp only [Except.ok.injEq] at h; subst h; first | exact .refl T | exact kin_set _ _ _)

/-- When today's runtime gives an account the length that the program says. -/
theorem measure_kin {instr : InstrInfo} {T U : TxnCtx} {j n : Nat} {x : Account} (hj : j < instr.accounts.size) (e : T.accounts[idxOf instr j]? = some x) (h : measure_ T instr j n = .ok U) :
    Kin T U ∧ (n = x.data.size ∨ (T.programKey? instr = some x.owner ∧ Writes instr (idxOf instr j))) := by
  unfold measure_ at h
  rw [instrAcct_eq hj, e] at h
  simp only [Option.map_some] at h
  split at h
  · obtain ⟨a, b⟩ := length_kin hj e h; exact ⟨a, .inr b⟩
  · rename_i c; cases h; exact ⟨.refl T, .inl (Decidable.not_not.1 c).symm⟩

/-- The account with that length, and other lamports. -/
theorem Tame.sized {prog : Option Pubkey} {w : Prop} {x : Account} {n : Nat} (lam : Nat) (small : n ≤ maxPermittedDataLength) (h : n = x.data.size ∨ (prog = some x.owner ∧ w)) : Tame prog w x { x with lamports := lam, data := SolanaLift.Layout.sized x.data n } :=
  ⟨rfl, .inr (by rw [sized_size]; exact small), h.imp_left fun h => ⟨by rw [h]; exact sized_self _, rfl⟩⟩

#assert_std_axioms Pair.lamports Pair.data Pair.owner
end SolanaLift.Layout
