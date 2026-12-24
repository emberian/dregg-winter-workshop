-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Accounts
import SolanaLift.Layout.Sim
import Svm.Proof.AlignedRecord

/-!
# What a program leaves is read back the same

Over the one buffer the runtime reads each account's header and data out of it. Over regions the data is the account's already, and the headers are in a buffer that has nothing else (`compact`).

`Worlds`: what is between the memories and the tables of the two runs while the program runs. `Worlds.pull`: when the runtime looks, the accounts have what their regions have. `read_back`: when today's runtime takes what the program left, the
older one does, and both have the same accounts and the same count of what they grew by; when today's refuses, the older one does, for the same reason, unless it refused because the transaction's accounts grew as much as they may.
-/

namespace SolanaLift.Layout
open Svm SolanaLift.Refine SolanaLift.Path
open Svm.Deserialize (M upd abiV1Step abiV1 u64At)

set_option autoImplicit false

/-- What is so of the memories and the accounts of the two runs, but for the accounts `amb` of the programs that wait for this one. -/
structure Worlds (lag : Nat) (T₀ : TxnCtx) (instr : InstrInfo) (regions : Array RegionDesc) (amb : Nat → Prop) (T T' : TxnCtx) (a b : Memory) : Prop where
  tables : Tables (fun k => amb k ∨ ∃ j, j < instr.accounts.size ∧ Fresh instr j ∧ idxOf instr j = k ∧ T'.canDataBeChanged instr j = .ok ()) T T'
  delta : a.resizeDelta = T.resizeDelta
  count : T.resizeDelta - tableSum instr regions T + lag = b.resizeDelta - total b
  cap : b.resizeDelta ≤ maxAccountDataAllocsPerTxn
  plain : ∀ (k : Nat) (d : RegionDesc) (r : InputRegion), regions[k]? = some d → b.input[k]? = some r → d.account = none → r.data.size = d.regionSz
  headers : ∀ (k : Nat) (d : RegionDesc) (r : InputRegion), regions[k]? = some d → b.input[k]? = some r → d.account = none → r.writable = true
  region : ∀ j m h d, j < instr.accounts.size → Fresh instr j → Placed T₀ instr regions j m h d → ∃ (r : InputRegion) (a' : Account), b.input[m + 1]? = some r ∧ T'.accounts[idxOf instr j]? = some a' ∧
    r.writable = (T'.canDataBeChanged instr j).isOk ∧ (r.writable = false → r.data = a'.data) ∧ (acctOf T instr j).data.size ≤ r.data.size

section
variable {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {lag : Nat} {amb L : Nat → Prop} {T T' T₀ : TxnCtx} {a b : Memory}

/-- The table when the regions before `q` were looked at. -/
structure Pulled (T₀ T' : TxnCtx) (instr : InstrInfo) (regions : Array RegionDesc) (b : Memory) (q : Nat) (U : TxnCtx) : Prop where
  fields : U.keys = T'.keys ∧ U.returnData = T'.returnData ∧ U.stack = T'.stack ∧ U.trace = T'.trace ∧ U.currentIdx = T'.currentIdx ∧ U.txnInstrData = T'.txnInstrData ∧ U.resizeDelta = b.resizeDelta ∧ U.accounts.size = T'.accounts.size
  done : ∀ j m h d r a', j < instr.accounts.size → Fresh instr j → Placed T₀ instr regions j m h d → b.input[m + 1]? = some r → T'.accounts[idxOf instr j]? = some a' → U.accounts[idxOf instr j]? = some (if m + 1 < q then { a' with data := r.data } else a')
  rest : ∀ k, (∀ j, j < instr.accounts.size → Fresh instr j → idxOf instr j ≠ k) → U.accounts[k]? = T'.accounts[k]?

theorem foldl_index {α β : Type} (f : β → α → β) (I : Nat → β → Prop) (l : List α) (b : β) (h0 : I 0 b) (h : ∀ q b (hq : q < l.length), I q b → I (q + 1) (f b l[q])) : I l.length (l.foldl f b) := by
  have key : ∀ (l' : List α) (q : Nat) (b : β), (∀ i (hi : i < l'.length), ∃ hq : q + i < l.length, l[q + i] = l'[i]) → q + l'.length = l.length → I q b → I l.length (l'.foldl f b) := by
    intro l'
    induction l' with
    | nil => intro q b _ e i; simp only [List.length_nil, Nat.add_zero] at e; rw [← e]; exact i
    | cons x l' ih =>
      intro q b m e i
      obtain ⟨hq, ex⟩ := m 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at ex hq
      refine ih (q + 1) (f b x) (fun i hi => ?_) (by simp only [List.length_cons] at e; omega) (ex ▸ h q b hq i)
      obtain ⟨hq', ex'⟩ := m (i + 1) (by simp; omega)
      exact ⟨by omega, by simpa [show q + 1 + i = q + (i + 1) by omega] using ex'⟩
  exact key l 0 b (fun i hi => ⟨by omega, by simp⟩) (by omega) h0

theorem Worlds.pulled (K : Known T₀ instr regions metas) (W : Worlds lag T₀ instr regions amb T T' a b) (n : regions.size = b.input.size) : Pulled T₀ T' instr regions b regions.size (pullAccounts regions instr T' b) := by
  unfold pullAccounts
  rw [← Array.foldl_toList]
  have len : (regions.zip b.input).toList.length = regions.size := by simp [n]
  rw [← len]
  refine foldl_index _ (Pulled T₀ T' instr regions b) _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun j m h d r a' _ _ _ _ e => by rw [ite_eq_right (Nat.not_lt_zero _)]; exact e, fun _ _ => rfl⟩ fun q U hq I => ?_
  have hq1 : q < regions.size := by rw [← len]; exact hq
  have hq2 : q < b.input.size := by rw [← n]; exact hq1
  have el : (regions.zip b.input).toList[q] = (regions[q], b.input[q]) := by simp
  rw [el]
  dsimp only
  have gd := Array.getElem?_eq_getElem hq1
  have gr := Array.getElem?_eq_getElem hq2
  have move : ∀ {j m h d}, Placed T₀ instr regions j m h d → m + 1 ≠ q → (m + 1 < q + 1 ↔ m + 1 < q) := fun _ _ => by omega
  rcases K.table.of_ q _ gd with x | ⟨j, m, h, hj, f, e, p, -⟩
  · rw [x.2.1]
    refine ⟨I.fields, fun j m h d r a' hj f p hr ha => ?_, I.rest⟩
    have ne : m + 1 ≠ q := fun e => by have := p.data; rw [e, gd] at this; cases this; rw [p.dataOf.2.1] at x; cases x.2.1
    rw [I.done j m h d r a' hj f p hr ha]
    simp only [move p ne]
  · rw [p.dataOf.2.1, p.dataOf.1]
    dsimp only
    obtain ⟨r, a', hr, ha, w, nw, -⟩ := W.region j m h _ hj f p
    rw [← e, gr] at hr; cases hr
    have now := I.done j m h _ _ a' hj f p (by rw [← e]; exact gr) ha
    rw [ite_eq_right (by omega)] at now
    have ch : U.canDataBeChanged instr j = T'.canDataBeChanged instr j := by
      rw [change_eq hj now, change_eq hj ha]; simp only [TxnCtx.programKey?, I.fields.1]
    unfold TxnCtx.syncMappedData
    rw [ch, ← w, Bool.and_self, instrAcct_eq hj, now]
    simp only [Option.map_some, ite_true]
    have others : ∀ j' m' h' d', j' < instr.accounts.size → Fresh instr j' → Placed T₀ instr regions j' m' h' d' → m' + 1 = q → j' = j := fun j' m' h' d' hj' f' p' e' => by
      have := p'.data; rw [e', gd] at this; cases this
      have := p'.dataOf.2.1; rw [p.dataOf.2.1] at this; exact (Option.some.inj this).symm
    have same_m : ∀ m' h' d', Placed T₀ instr regions j m' h' d' → m' + 1 = q := fun m' h' d' p' => K.table.one _ _ _ _ j p'.data gd p'.dataOf.2.1 p.dataOf.2.1
    by_cases wr : b.input[q].writable = true
    · rw [ite_eq_left wr]
      refine ⟨⟨I.fields.1, I.fields.2.1, I.fields.2.2.1, I.fields.2.2.2.1, I.fields.2.2.2.2.1, I.fields.2.2.2.2.2.1, I.fields.2.2.2.2.2.2.1, by simp only [TxnCtx.setAccount, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact I.fields.2.2.2.2.2.2.2⟩,
        fun j' m' h' d' r' x hj' f' p' hr' hx => ?_, fun k no => ?_⟩
      · rw [set_get now]
        by_cases c : idxOf instr j = idxOf instr j'
        · obtain rfl := fresh_one K.few hj hj' f f' c
          have := same_m _ _ _ p'
          rw [ite_eq_left rfl, ite_eq_left (by omega)]
          rw [this, gr] at hr'; cases hr'
          rw [ha] at hx; cases hx; rfl
        · rw [ite_eq_right c, I.done j' m' h' d' r' x hj' f' p' hr' hx]
          simp only [move p' fun e => c (by rw [others j' m' h' d' hj' f' p' e])]
      · rw [set_get now, ite_eq_right (no j hj f)]; exact I.rest k no
    · rw [ite_eq_right wr]
      refine ⟨I.fields, fun j' m' h' d' r' x hj' f' p' hr' hx => ?_, I.rest⟩
      rw [I.done j' m' h' d' r' x hj' f' p' hr' hx]
      by_cases c : m' + 1 = q
      · obtain rfl := others j' m' h' d' hj' f' p' c
        rw [c, gr] at hr'; cases hr'
        rw [ha] at hx; cases hx
        rw [ite_eq_right (by omega), ite_eq_left (by omega), nw (by simpa using wr)]
      · simp only [move p' c]

/-- The accounts that the program may change, and those of the programs that wait. -/
def Loose (amb : Nat → Prop) (instr : InstrInfo) (T' : TxnCtx) (k : Nat) : Prop := amb k ∨ ∃ j, j < instr.accounts.size ∧ Fresh instr j ∧ idxOf instr j = k ∧ T'.canDataBeChanged instr j = .ok ()

/-- **The accounts as the runtime finds them when it looks.** -/
theorem Worlds.pull (K : Known T₀ instr regions metas) (W : Worlds lag T₀ instr regions amb T T' a b) (n : regions.size = b.input.size) (away : ∀ j, j < instr.accounts.size → ¬ amb (idxOf instr j)) :
    Pair lag instr regions (Loose amb instr T') T (pullAccounts regions instr T' b) := by
  have I := W.pulled K n
  generalize pullAccounts regions instr T' b = U at I
  have there : ∀ j, j < instr.accounts.size → Fresh instr j → ∃ m h d r a', Placed T₀ instr regions j m h d ∧ b.input[m + 1]? = some r ∧ T'.accounts[idxOf instr j]? = some a' ∧ r.writable = (T'.canDataBeChanged instr j).isOk ∧
      (r.writable = false → r.data = a'.data) ∧ (acctOf T instr j).data.size ≤ r.data.size ∧ U.accounts[idxOf instr j]? = some { a' with data := r.data } := fun j hj f => by
    obtain ⟨m, h, d, p, -⟩ := K.table.placed j hj f
    obtain ⟨r, a', hr, ha, w, nw, g⟩ := W.region j m h d hj f p
    have := I.done j m h d r a' hj f p hr ha
    rw [ite_eq_left (Array.getElem?_eq_some_iff.1 p.data).1] at this
    exact ⟨m, h, d, r, a', p, hr, ha, w, nw, g, this⟩
  have ch : ∀ j, j < instr.accounts.size → Fresh instr j → U.canDataBeChanged instr j = T'.canDataBeChanged instr j := fun j hj f => by
    obtain ⟨m, h, d, r, a', p, hr, ha, w, nw, g, e⟩ := there j hj f
    rw [change_eq hj e, change_eq hj ha]; simp only [TxnCtx.programKey?, I.fields.1]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := I.fields
  have t := W.tables
  refine ⟨⟨t.keys.trans f1.symm, t.returnData.trans f2.symm, t.stack.trans f3.symm, t.trace.trans f4.symm, t.current.trans f5.symm, t.datas.trans f6.symm, t.size.trans f8.symm, fun k x x' hx hx' => ?_⟩, fun j hj f l => ?_, ?_, fun j hj f => ?_, by rw [f7]; exact W.cap, fun j hj f => ?_⟩
  · by_cases c : ∃ j, j < instr.accounts.size ∧ Fresh instr j ∧ idxOf instr j = k
    · obtain ⟨j, hj, f, rfl⟩ := c
      obtain ⟨m, h, d, r, a', p, hr, ha, w, nw, g, e⟩ := there j hj f
      rw [e] at hx'; cases hx'
      obtain ⟨g1, g2, g3, g4⟩ := t.acct _ x a' hx ha
      refine ⟨g1, g2, g3, fun nl => (g4 nl).trans (nw ?_).symm⟩
      rw [w]
      cases hv : T'.canDataBeChanged instr j with
      | ok u => exact (nl (.inr ⟨j, hj, f, rfl, hv⟩)).elim
      | error e => rfl
    · rw [I.rest k fun j hj f e => c ⟨j, hj, f, e⟩] at hx'
      exact t.acct k x x' hx hx'
  · rcases l with l | ⟨j', hj', f', e, o⟩
    · exact (away j hj l).elim
    · obtain rfl := fresh_one K.few hj' hj f' f e
      rw [ch _ hj f]; exact o
  · rw [f7, W.count]
    congr 2
    unfold total tableSum
    congr 1
    apply List.ext_getElem? fun k => ?_
    simp only [List.getElem?_map, Array.getElem?_toList]
    by_cases hk : k < regions.size
    · have hk' : k < b.input.size := by rw [← n]; exact hk
      rw [Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem hk']
      simp only [Option.map_some, Option.some.injEq]
      have gd := Array.getElem?_eq_getElem hk
      have gr := Array.getElem?_eq_getElem hk'
      rcases K.table.of_ k _ gd with x | ⟨j, m, h, hj, f, e, p, -⟩
      · rw [x.2.1]; exact W.plain k _ _ gd gr x.2.1
      · rw [p.dataOf.2.1]
        obtain ⟨m', h', d', r, a', p', hr, ha, w, nw, g, e'⟩ := there j hj f
        have := K.table.one _ _ _ _ j p'.data gd p'.dataOf.2.1 p.dataOf.2.1
        rw [this, gr] at hr; cases hr
        dsimp only
        rw [get_acct e']
    · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]; rfl
  · obtain ⟨m, h, d, r, a', p, hr, ha, w, nw, g, e⟩ := there j hj f
    rw [get_acct e]; exact g
  · obtain ⟨m, h, d, r, a', p, hr, ha, w, nw, g, e⟩ := there j hj f
    exact ⟨_, e⟩

/-! ## The buffers afterwards -/

/-- **Today's buffer has each region's bytes** at the region's place in it. -/
theorem after_get (K : Known T₀ instr regions metas) {sr : Serialized} (hr : sr.regions = regions) (inb : ∀ (k : Nat) (d : RegionDesc), regions[k]? = some d → d.direct = false → d.bufOff + d.regionSz ≤ sr.buffer.size) (n : regions.size = b.input.size)
    (plain : ∀ (k : Nat) (d : RegionDesc) (r : InputRegion), regions[k]? = some d → b.input[k]? = some r → d.account = none → r.data.size = d.regionSz) :
    (sr.bufferAfter b.input).size = sr.buffer.size ∧ ∀ (k : Nat) (d : RegionDesc) (r : InputRegion), regions[k]? = some d → b.input[k]? = some r → d.direct = false → ∀ o, o < d.regionSz → (sr.bufferAfter b.input).get! (d.bufOff + o) = r.data.get! o := by
  unfold Serialized.bufferAfter
  rw [← Array.foldl_toList, hr]
  have len : (regions.zip b.input).toList.length = regions.size := by simp [n]
  have key := foldl_index (fun (buf : ByteArray) (x : RegionDesc × InputRegion) => if x.1.direct then buf else x.2.data.copySlice 0 buf x.1.bufOff x.2.data.size)
    (fun q B => B.size = sr.buffer.size ∧ ∀ (k : Nat) (d : RegionDesc) (r : InputRegion), k < q → regions[k]? = some d → b.input[k]? = some r → d.direct = false → ∀ o, o < d.regionSz → B.get! (d.bufOff + o) = r.data.get! o)
    (regions.zip b.input).toList sr.buffer ⟨rfl, fun k _ _ h => absurd h (Nat.not_lt_zero k)⟩ fun q B hq I => by
      have hq1 : q < regions.size := by rw [← len]; exact hq
      have hq2 : q < b.input.size := by rw [← n]; exact hq1
      have el : (regions.zip b.input).toList[q] = (regions[q], b.input[q]) := by simp
      rw [el]
      dsimp only
      have gd := Array.getElem?_eq_getElem hq1
      have gr := Array.getElem?_eq_getElem hq2
      obtain ⟨I1, I2⟩ := I
      cases hd : regions[q].direct with
      | true =>
        rw [ite_eq_left rfl]
        refine ⟨I1, fun k d r hk hk1 hk2 e o ho => I2 k d r ?_ hk1 hk2 e o ho⟩
        have : k ≠ q := fun c => by subst c; rw [gd] at hk1; cases hk1; rw [hd] at e; cases e
        omega
      | false =>
        rw [ite_eq_right (by simp)]
        have acc : regions[q].account = none := by
          rcases K.table.of_ q _ gd with x | ⟨j, m, h, hj, f, e, p, -⟩
          · exact x.2.1
          · rw [p.dataOf.1] at hd; cases hd
        have sz := plain q _ _ gd gr acc
        have fit := inb q _ gd hd
        have w := wrote_copy b.input[q].data B regions[q].bufOff (by rw [I1, sz]; exact fit)
        refine ⟨w.size.trans I1, fun k d r hk hk1 hk2 e o ho => ?_⟩
        by_cases c : k = q
        · subst c
          rw [gd] at hk1; cases hk1
          rw [gr] at hk2; cases hk2
          rw [w.get _ (by rw [I1]; omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
        · have ap := K.table.apart k q d _ (by omega) hk1 gd e hd
          have := inb k d hk1 e
          rw [w.get _ (by rw [I1]; omega), ite_eq_right (by omega)]
          exact I2 k d r (by omega) hk1 hk2 e o ho
  rw [len] at key
  exact ⟨key.1, fun k d r h1 h2 => key.2 k d r (Array.getElem?_eq_some_iff.1 h1).1 h1 h2⟩

/-- **The older buffer is the region**, all of it. -/
theorem after_whole {sr : Serialized} {B : ByteArray} (hr : sr.regions = #[wholeRegion sr.buffer.size]) (s : B.size = sr.buffer.size) (x : InputRegion) (hx : x.data = B) : sr.bufferAfter #[x] = B := by
  unfold Serialized.bufferAfter
  rw [hr]
  simp only [← Array.foldl_toList]
  rw [show (#[wholeRegion sr.buffer.size].zip #[x]).toList = [(wholeRegion sr.buffer.size, x)] by simp, List.foldl_cons, List.foldl_nil, hx]
  show B.copySlice 0 sr.buffer 0 B.size = B
  have w := wrote_copy B sr.buffer 0 (by omega)
  apply Cpi.ba_ext (w.size.trans s.symm)
  intro i hi
  rw [w.size] at hi
  rw [w.get i hi, ite_eq_left (by omega)]; rfl

/-- One table after another. -/
theorem both {α β : Type} {a b c : α} {x y z : β} (h : c = b ∧ z = y) (g : b = a ∧ y = x) : c = a ∧ z = x := ⟨h.1.trans g.1, h.2.trans g.2⟩

/-! ## Two loops -/

/-- One loop over today's accounts, and one over the older ones: both go on, or both stop for the same reason, unless today's stops because the transaction's accounts grew as much as they may. -/
def Two {α : Type} (x y : M α) (T T' : TxnCtx) (R : α → α → TxnCtx → TxnCtx → Prop) : Prop :=
  match y.run T' with
  | (.ok v, U') => ∃ u U, x.run T = (.ok u, U) ∧ R u v U U'
  | (.error e, _) => e = .maxAccountsDataAllocationsExceeded ∨ ∃ U, x.run T = (.error e, U)

theorem Two.bind {α β : Type} {x y : M α} {f g : α → M β} {R : α → α → TxnCtx → TxnCtx → Prop} {R' : β → β → TxnCtx → TxnCtx → Prop} (h : Two x y T T' R) (hf : ∀ u v U U', R u v U U' → Two (f u) (g v) U U' R') :
    Two (x >>= f) (y >>= g) T T' R' := by
  unfold Two at h ⊢
  rw [AlignedOutput.run_bind, AlignedOutput.run_bind]
  rcases hy : y.run T' with ⟨r, U'⟩
  rw [hy] at h
  cases r with
  | ok v =>
    obtain ⟨u, U, e, q⟩ := h
    rw [e]
    exact hf u v U U' q
  | error e =>
    rcases h with h | ⟨U, e'⟩
    · exact .inl h
    · rw [e']; exact .inr ⟨U, rfl⟩

theorem Two.pure {α : Type} {u v : α} {R : α → α → TxnCtx → TxnCtx → Prop} (h : R u v T T') : Two (Pure.pure u) (Pure.pure v) T T' R := ⟨u, T, rfl, h⟩
theorem Two.throw {α : Type} (e : InstrError) {R : α → α → TxnCtx → TxnCtx → Prop} : Two (MonadExcept.throw e : M α) (MonadExcept.throw e) T T' R := .inr ⟨T, rfl⟩

/-- A change that both runtimes make of the accounts. -/
theorem Two.upd {f g : TxnCtx → Except InstrError TxnCtx} {R : TxnCtx → TxnCtx → Prop} (h1 : ∀ x, g T' = .error x → x = .maxAccountsDataAllocationsExceeded ∨ f T = .error x) (h2 : ∀ U', g T' = .ok U' → ∃ U, f T = .ok U ∧ R U U') :
    Two (Deserialize.upd f) (Deserialize.upd g) T T' fun _ _ => R := by
  unfold Two Deserialize.upd
  simp only [AlignedOutput.run_bind, AlignedOutput.run_get]
  cases hg : g T' with
  | ok U' =>
    obtain ⟨U, e, r⟩ := h2 U' hg
    rw [e]; exact ⟨(), U, rfl, r⟩
  | error x =>
    rcases h1 x hg with h | h
    · exact .inl h
    · rw [h]; exact .inr ⟨T, rfl⟩

/-! ## The loop over the accounts -/

attribute [local irreducible] near compact

/-- What the loop knows when it comes to place `i`: which accounts it has seen, and what those that it has not seen have. -/
structure Reading (lag : Nat) (instr : InstrInfo) (regions : Array RegionDesc) (B B' : TxnCtx) (L : Nat → Prop) (D : Nat → ByteArray) (i : Nat) (been : Array Nat) (T T' : TxnCtx) : Prop where
  pair : Pair lag instr regions (fun k => L k ∧ ¬ k ∈ been) T T'
  seen : ∀ k, k ∈ been ↔ ∃ j, j < i ∧ Fresh instr j ∧ idxOf instr j = k
  data : ∀ j, i ≤ j → j < instr.accounts.size → Fresh instr j → ∃ x, T'.accounts[idxOf instr j]? = some x ∧ x.data = D j
  /-- Those that it has not seen are as they were in `B` and `B'`, in both. -/
  rest : ∀ k, ¬ k ∈ been → T'.accounts[k]? = B'.accounts[k]? ∧ T.accounts[k]? = B.accounts[k]?
  kin : Kin B' T'
  tame : ∀ (k : Nat) (x y : Account), B'.accounts[k]? = some x → T'.accounts[k]? = some y → Tame (B'.programKey? instr) (Writes instr k) x y

/-- The two buffers when the program has ended: the same header at both places of each account, and in the older one its data after that, with zeros. -/
structure Ended (t : TxnCtx) (instr : InstrInfo) (D : Nat → ByteArray) (B C : ByteArray) : Prop where
  head : ∀ j, j < instr.accounts.size → Fresh instr j → ∀ o, o < 88 → C.get! (compact instr j + o) = B.get! (near t instr j + o)
  fitC : ∀ j, j < instr.accounts.size → Fresh instr j → compact instr j + 88 ≤ C.size
  fitB : ∀ j, j < instr.accounts.size → Fresh instr j → near t instr j + 88 + ((acctOf t instr j).data.size + 10240) ≤ B.size
  data : ∀ j, j < instr.accounts.size → Fresh instr j → ∀ n, n ≤ (acctOf t instr j).data.size + 10240 → B.extract (near t instr j + 88) (near t instr j + 88 + n) = sized (D j) n

theorem two_acct {j : Nat} (hj : j < instr.accounts.size) {a a' : Account} (e : T.accounts[idxOf instr j]? = some a) (e' : T'.accounts[idxOf instr j]? = some a') :
    Two (Deserialize.acctOf instr j) (Deserialize.acctOf instr j) T T' fun u v U U' => a = u ∧ a' = v ∧ T = U ∧ T' = U' := by
  unfold Two
  rw [AlignedOutput.run_acct (idx := idxOf instr j) (a := a') (by rw [instrAcct_eq hj, e']; rfl), AlignedOutput.run_acct (idx := idxOf instr j) (a := a) (by rw [instrAcct_eq hj, e]; rfl)]
  exact ⟨a, T, rfl, rfl, rfl, rfl, rfl⟩

theorem two_get {β : Type} {f g : TxnCtx → M β} {R : β → β → TxnCtx → TxnCtx → Prop} (h : Two (f T) (g T') T T' R) : Two (get >>= f) (get >>= g) T T' R :=
  Two.bind (R := fun u v U U' => u = T ∧ v = T' ∧ U = T ∧ U' = T') ⟨T, T, rfl, rfl, rfl, rfl, rfl⟩ fun _ _ _ _ ⟨a, b, c, d⟩ => by subst a; subst b; subst c; subst d; exact h

theorem Two.weaken {α : Type} {x y : M α} {R R' : α → α → TxnCtx → TxnCtx → Prop} (h : Two x y T T' R) (w : ∀ u v U U', R u v U U' → R' u v U U') : Two x y T T' R' := by
  unfold Two at h ⊢
  split at h
  · obtain ⟨u, U, e, q⟩ := h; exact ⟨u, U, e, w _ _ _ _ q⟩
  · exact h

/-- Something that is done if it is needed, and then the rest. -/
theorem two_when {β : Type} {c c' : Prop} [Decidable c] [Decidable c'] {x y : M Unit} {k k' : M β} {R : β → β → TxnCtx → TxnCtx → Prop} (Q : TxnCtx → TxnCtx → Prop) (hc : c ↔ c') (h : c' → Two x y T T' fun _ _ => Q) (h' : ¬ c' → Q T T')
    (hk : ∀ U U', Q U U' → Two k k' U U' R) : Two (if c then x >>= fun _ => k else k) (if c' then y >>= fun _ => k' else k') T T' R := by
  by_cases e : c'
  · rw [ite_eq_left (hc.2 e), ite_eq_left e]; exact (h e).bind fun _ _ U U' q => hk U U' q
  · rw [ite_eq_right (fun n => e (hc.1 n)), ite_eq_right e]; exact hk T T' (h' e)

theorem two_guard {β : Type} {c c' : Prop} [Decidable c] [Decidable c'] (e : InstrError) {k k' : M β} {R : β → β → TxnCtx → TxnCtx → Prop} (hc : c ↔ c') (hk : ¬ c' → Two k k' T T' R) :
    Two (if c then (MonadExcept.throw e : M Unit) >>= fun _ => k else k) (if c' then (MonadExcept.throw e : M Unit) >>= fun _ => k' else k') T T' R := by
  by_cases h : c'
  · rw [ite_eq_left (hc.2 h), ite_eq_left h]; exact .inr ⟨T, rfl⟩
  · rw [ite_eq_right (fun n => h (hc.1 n)), ite_eq_right h]; exact hk h

/-- The account's data, as each runtime takes it. -/
theorem two_data {β : Type} (K : Known T₀ instr regions metas) (P : Pair lag instr regions L T T') {j : Nat} (hj : j < instr.accounts.size) (f : Fresh instr j) {a a' : Account} (e : T.accounts[idxOf instr j]? = some a)
    (e' : T'.accounts[idxOf instr j]? = some a') {n : Nat} (small : n ≤ maxPermittedDataLength) {k k' : M β} {R : β → β → TxnCtx → TxnCtx → Prop}
    (hk : ∀ U U', Pair lag instr regions (fun k => L k ∧ k ≠ idxOf instr j) U U' → (∀ k, k ≠ idxOf instr j → U'.accounts[k]? = T'.accounts[k]? ∧ U.accounts[k]? = T.accounts[k]?) → U'.accounts[idxOf instr j]? = some { a' with data := sized a'.data n } → Kin T' U' →
      (n = a'.data.size ∨ (T'.programKey? instr = some a'.owner ∧ Writes instr (idxOf instr j))) → Two k k' U U' R) :
    Two (get >>= fun t => match t.canDataBeResized instr j n with
        | .ok () => upd (fun t => t.setDataFromSlice instr j (sized a'.data n)) >>= fun _ => k
        | .error e => if a.data.size ≠ n ∨ a.data ≠ sized a'.data n then (MonadExcept.throw e : M Unit) >>= fun _ => k else k)
      (if a'.data.size ≠ n then upd (fun t => t.setDataLength instr j n) >>= fun _ => k' else k') T T' R := by
  obtain ⟨d1, d2⟩ := P.data K hj f e' small
  have sm := sized_size a'.data n
  have ia : T.instrAcct? instr j = some (idxOf instr j, a) := by rw [instrAcct_eq hj, e]; rfl
  have ia' : T'.instrAcct? instr j = some (idxOf instr j, a') := by rw [instrAcct_eq hj, e']; rfl
  have left : ∀ (g : TxnCtx → Except InstrError TxnCtx) (β : Type) (k : M β) (T : TxnCtx), (upd g >>= fun _ => k).run T = match g T with | .ok U => k.run U | .error x => (.error x, T) := fun g β k T => by
    unfold Deserialize.upd
    simp only [AlignedOutput.run_bind, AlignedOutput.run_get]
    cases g T <;> rfl
  have l : (get >>= fun t => match t.canDataBeResized instr j n with
        | .ok () => upd (fun t => t.setDataFromSlice instr j (sized a'.data n)) >>= fun _ => k
        | .error e => if a.data.size ≠ n ∨ a.data ≠ sized a'.data n then (MonadExcept.throw e : M Unit) >>= fun _ => k else k : M β).run T = match takeOver T instr j (sized a'.data n) with | .ok U => k.run U | .error x => (.error x, T) := by
    rw [AlignedOutput.run_bind, AlignedOutput.run_get]
    dsimp only
    unfold takeOver
    rw [sm]
    cases hr : T.canDataBeResized instr j n with
    | ok u => exact left _ _ _ _
    | error x =>
      rw [ia]
      dsimp only
      by_cases c : a.data = sized a'.data n
      · rw [ite_eq_right (by rw [c, sm]; simp), ite_eq_right (by simpa using c)]
      · rw [ite_eq_left (.inr c), ite_eq_left c]; rfl
  have r : (if a'.data.size ≠ n then upd (fun t => t.setDataLength instr j n) >>= fun _ => k' else k' : M β).run T' = match measure_ T' instr j n with | .ok U => k'.run U | .error x => (.error x, T') := by
    unfold measure_
    rw [ia']
    dsimp only
    split
    · exact left _ _ _ _
    · rfl
  unfold Two
  rw [l, r]
  cases hm : measure_ T' instr j n with
  | ok U' =>
    obtain ⟨U, h1, h2, h3, h4⟩ := d2 U' hm
    obtain ⟨kn, ow⟩ := measure_kin hj e' hm
    rw [h1]; exact hk U U' h2 h3 h4 kn ow
  | error x =>
    rcases d1 x hm with h | h
    · exact .inl h
    · rw [h]; exact .inr ⟨T, rfl⟩

theorem Two.left {α : Type} {x x' y : M α} {R : α → α → TxnCtx → TxnCtx → Prop} (e : x.run T = x'.run T) (h : Two x' y T T' R) : Two x y T T' R := by unfold Two at h ⊢; rw [e]; exact h

/-- The same, by which way the older runtime goes. -/
theorem two_data_ways {β : Type} (K : Known T₀ instr regions metas) (P : Pair lag instr regions L T T') {j : Nat} (hj : j < instr.accounts.size) (f : Fresh instr j) {a a' : Account} (e : T.accounts[idxOf instr j]? = some a)
    (e' : T'.accounts[idxOf instr j]? = some a') {n : Nat} (small : n ≤ maxPermittedDataLength) {k k' : M β} {R : β → β → TxnCtx → TxnCtx → Prop}
    (hk : ∀ U U', Pair lag instr regions (fun k => L k ∧ k ≠ idxOf instr j) U U' → (∀ k, k ≠ idxOf instr j → U'.accounts[k]? = T'.accounts[k]? ∧ U.accounts[k]? = T.accounts[k]?) → U'.accounts[idxOf instr j]? = some { a' with data := sized a'.data n } → Kin T' U' →
      (n = a'.data.size ∨ (T'.programKey? instr = some a'.owner ∧ Writes instr (idxOf instr j))) → Two k k' U U' R) :
    (T.canDataBeResized instr j n = .ok () → Two (upd (fun t => t.setDataFromSlice instr j (sized a'.data n)) >>= fun _ => k) (if a'.data.size ≠ n then upd (fun t => t.setDataLength instr j n) >>= fun _ => k' else k') T T' R) ∧
    ∀ x, T.canDataBeResized instr j n = .error x → Two (if a.data.size ≠ n ∨ a.data ≠ sized a'.data n then (MonadExcept.throw x : M Unit) >>= fun _ => k else k)
      (if a'.data.size ≠ n then upd (fun t => t.setDataLength instr j n) >>= fun _ => k' else k') T T' R := by
  have h := two_data K P hj f e e' small hk
  exact ⟨fun r => h.left (by rw [AlignedOutput.run_bind get, AlignedOutput.run_get]; dsimp only; rw [r]), fun x r => h.left (by rw [AlignedOutput.run_bind get, AlignedOutput.run_get]; dsimp only; rw [r])⟩

/-- What the loop does last with an account. -/
theorem two_owner {T₁ Tₒ : TxnCtx} (P : Pair lag instr regions L T T₁) {j : Nat} (hj : j < instr.accounts.size) {a' : Account} (e' : T₁.accounts[idxOf instr j]? = some a') (nl : ¬ L (idxOf instr j)) (o1 : ∀ k, k ≠ idxOf instr j → T₁.accounts[k]? = T'.accounts[k]? ∧ T.accounts[k]? = Tₒ.accounts[k]?)
    (o : Pubkey) (n n' : Nat) (seen : Array Nat) :
    Two (Deserialize.acctOf instr j >>= fun a => if a.owner ≠ o then upd (fun t => t.setOwner instr j o) >>= fun _ => pure (ForInStep.yield (n, seen)) else pure (ForInStep.yield (n, seen)))
      (Deserialize.acctOf instr j >>= fun a => if a.owner ≠ o then upd (fun t => t.setOwner instr j o) >>= fun _ => pure (ForInStep.yield (n', seen)) else pure (ForInStep.yield (n', seen))) T T₁
      fun u v U U' => u = .yield (n, seen) ∧ v = .yield (n', seen) ∧ Pair lag instr regions L U U' ∧ (∀ k, k ≠ idxOf instr j → U'.accounts[k]? = T'.accounts[k]? ∧ U.accounts[k]? = Tₒ.accounts[k]?) ∧ Kin T₁ U' ∧
        ∃ y, U'.accounts[idxOf instr j]? = some y ∧ Tame (T₁.programKey? instr) (Writes instr (idxOf instr j)) a' y := by
  obtain ⟨a, e⟩ := P.same.get e'
  obtain ⟨-, w, -, -⟩ := P.same.acct _ _ _ e e'
  refine (two_acct hj e e').bind fun u v W W' h => ?_
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  refine two_when (Q := fun U U' => Pair lag instr regions L U U' ∧ (∀ k, k ≠ idxOf instr j → U'.accounts[k]? = T'.accounts[k]? ∧ U.accounts[k]? = Tₒ.accounts[k]?) ∧ Kin T₁ U' ∧ ∃ y, U'.accounts[idxOf instr j]? = some y ∧ Tame (T₁.programKey? instr) (Writes instr (idxOf instr j)) a' y)
    (by rw [w]) (fun _ => ?_) (fun _ => ⟨P, o1, .refl _, _, e', .refl _ _ _⟩) fun X X' q => Two.pure ⟨rfl, rfl, q⟩
  obtain ⟨h1, h2⟩ := P.owner hj e' nl o
  exact Two.upd (fun x h => .inr (h1 x h)) fun U' h => by
    obtain ⟨U, a, b, c, d⟩ := h2 U' h
    obtain ⟨kn, ow⟩ := owner_kin hj e' h
    exact ⟨U, a, b, fun k ne => both (c k ne) (o1 k ne), kn, _, d, rfl, .inl rfl, .inr ow⟩

set_option maxHeartbeats 1000000 in
/-- **One account is read back the same.** -/
theorem read_one {t B₀ B₀' : TxnCtx} (K : Known T₀ instr regions metas) {cfg cfg' : SerializeCfg} (hc : cfg.vasAdjust = false) (hv : cfg'.vasAdjust = true) (hd : cfg'.directMapping = true) (res : Resolves t instr) {D : Nat → ByteArray} {B C : ByteArray}
    (E : Ended t instr D B C) {pre pre' : Array Nat} (hp : ∀ j, j < instr.accounts.size → pre.getD j 0 = legacyPreLen t instr j) (hp' : ∀ j, j < instr.accounts.size → pre'.getD j 0 = legacyPreLen t instr j)
    {i : Nat} (hi : i < instr.accounts.size) {seen : Array Nat} (G : Reading lag instr regions B₀ B₀' L D i seen T T') :
    Two (abiV1Step cfg instr pre B i (near t instr i, seen)) (abiV1Step cfg' instr pre' C i (compact instr i, seen)) T T'
      fun u v U U' => ∃ seen', u = .yield (near t instr (i + 1), seen') ∧ v = .yield (compact instr (i + 1), seen') ∧ Reading lag instr regions B₀ B₀' L D (i + 1) seen' U U' := by
  have known : seen.contains (idxOf instr i) = true ↔ ¬ Fresh instr i := by
    rw [Array.contains_iff_mem, G.seen]
    constructor
    · rintro ⟨j, hj, f, e⟩ f'
      have := fresh_one K.few (by omega) hi f f' e; omega
    · intro nf
      cases hdu : Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
      | none => exact (nf hdu).elim
      | some first =>
        obtain ⟨h1, h2, h3⟩ := duplicateOf_first instr.accounts i first hdu
        refine ⟨first, h1, h3, ?_⟩
        unfold Serialize.duplicateOf at hdu
        obtain ⟨hf, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hdu
        rw [List.getElem_take, Array.getElem_toList] at hp
        simp only [Serialize.indexByte, beq_iff_eq] at hp
        have hp := congrArg Fin.val hp
        have a := K.few first h2; have b := K.few i hi
        simp only [Fin.val_ofNat] at hp
        have e1 : instr.accounts[first].indexInTxn = idxOf instr first := by simp [idxOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2]
        rw [e1] at hp
        change idxOf instr first % 256 = idxOf instr i % 256 at hp
        omega
  unfold abiV1Step
  dsimp only
  change Two (if seen.contains (idxOf instr i) = true then _ else _) (if seen.contains (idxOf instr i) = true then _ else _) T T' _
  by_cases f : ¬ Fresh instr i
  · rw [ite_eq_left (known.2 f), ite_eq_left (known.2 f)]
    cases hdu : Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
    | none => exact (f hdu).elim
    | some first =>
      refine Two.pure ⟨seen, by rw [near_again hdu], by rw [compact, hdu]; rfl, G.pair, fun k => (G.seen k).trans ⟨fun ⟨j, h, q⟩ => ⟨j, by omega, q⟩, fun ⟨j, h, q⟩ => ⟨j, ?_, q⟩⟩, fun j h => G.data j (by omega), G.rest, G.kin, G.tame⟩
      by_cases c : j = i
      · subst c; exact (f q.1).elim
      · omega
  have f : Fresh instr i := Decidable.not_not.1 f
  rw [ite_eq_right (fun h => known.1 h f), ite_eq_right (fun h => known.1 h f)]
  -- What both buffers say of the account.
  have word : ∀ o, o + 8 ≤ 88 → u64At C (compact instr i + o) = u64At B (near t instr i + o) := fun o ho => loadLE_congr 8 _ _ fun k hk => by
    rw [Nat.add_assoc, Nat.add_assoc]; exact E.head i hi f _ (by omega)
  have key : C.extract (compact instr i + 40) (compact instr i + 40 + 32) = B.extract (near t instr i + 40) (near t instr i + 40 + 32) := by
    have h1 := E.fitC i hi f; have h2 := E.fitB i hi f
    apply Cpi.ba_ext
    · simp only [ByteArray.size_extract]; omega
    · intro k hk
      simp only [ByteArray.size_extract] at hk
      rw [Cpi.get_extract _ _ _ _ (by omega), Cpi.get_extract _ _ _ _ (by omega), Nat.add_assoc, Nat.add_assoc]
      exact E.head i hi f _ (by omega)
  have pl : legacyPreLen t instr i = (acctOf t instr i).data.size := by
    simp only [legacyPreLen, f, acctOf, idxOf]
  have nx := near_next hi f res
  have cx : compact instr (i + 1) = compact instr i + 104 := by rw [compact, f]; rfl
  simp only [hc, hv, hd, Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hp i hi, hp' i hi, pl, show AlignedRecord.lamportsOff = 72 from rfl, show AlignedRecord.dataLenOff = 80 from rfl,
    show AlignedRecord.ownerOff = 40 from rfl, show AlignedRecord.dataOff = 88 from rfl, word 72 (by decide), word 80 (by decide), key]
  obtain ⟨a', e', ad⟩ := G.data i (Nat.le_refl _) hi f
  obtain ⟨a, e⟩ := G.pair.same.get e'
  obtain ⟨g1, -, -, -⟩ := G.pair.same.acct _ _ _ e e'
  generalize u64At B (near t instr i + 72) = lam
  generalize hlen : u64At B (near t instr i + 80) = len
  refine (two_acct hi e e').bind fun u v U U' h => ?_
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  -- Its lamports.
  refine two_when (Q := fun U U' => Pair lag instr regions (fun k => L k ∧ ¬ k ∈ seen) U U' ∧ (∀ k, k ≠ idxOf instr i → U'.accounts[k]? = T'.accounts[k]? ∧ U.accounts[k]? = T.accounts[k]?) ∧ U'.accounts[idxOf instr i]? = some { a' with lamports := lam } ∧ Kin T' U')
    (by rw [g1]) (fun _ => ?_) (fun n => ⟨G.pair, fun _ _ => ⟨rfl, rfl⟩, by rw [e']; have := Decidable.not_not.1 n; subst this; rfl, .refl _⟩) fun U U' q => ?_
  · obtain ⟨h1, h2⟩ := G.pair.lamports K hi e' lam
    exact Two.upd (fun x h => .inr (h1 x h)) fun U' h => by obtain ⟨U, a, b, c, d⟩ := h2 U' h; exact ⟨U, a, b, c, d, lamports_kin hi e' h⟩
  obtain ⟨P1, o1, e1', k1⟩ := q
  obtain ⟨a1, e1⟩ := P1.same.get e1'
  refine two_guard _ Iff.rfl fun ok => ?_
  have ok1 : len ≤ (acctOf t instr i).data.size + 10240 := by unfold maxPermittedDataIncrease at ok; omega
  have ok2 : len ≤ maxPermittedDataLength := by omega
  refine (two_acct hi e1 e1').bind fun u v V V' h => ?_
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  -- Its data.
  rw [ite_eq_right (by have := E.fitB i hi f; omega), E.data i hi f len ok1, ← ad]
  refine two_get ?_
  -- Its owner, after its data.
  generalize hn : near t instr i + 88 + (maxPermittedDataIncrease + (acctOf t instr i).data.size + (Bytes.alignUp (acctOf t instr i).data.size bpfAlignOfU128 - (acctOf t instr i).data.size)) + AlignedRecord.rentEpochSize = n1
  generalize hn' : compact instr i + 88 + bpfAlignOfU128 + AlignedRecord.rentEpochSize = n2
  refine Two.weaken (R := fun u v U U' => u = .yield (n1, seen.push (idxOf instr i)) ∧ v = .yield (n2, seen.push (idxOf instr i)) ∧ Pair lag instr regions (fun k => (L k ∧ ¬ k ∈ seen) ∧ k ≠ idxOf instr i) U U' ∧
      (∀ k, k ≠ idxOf instr i → U'.accounts[k]? = T'.accounts[k]? ∧ U.accounts[k]? = T.accounts[k]?) ∧ Kin T' U' ∧ ∃ y, U'.accounts[idxOf instr i]? = some y ∧ Tame (T'.programKey? instr) (Writes instr (idxOf instr i)) a' y) ?_ fun u v X X' q => ?_
  · generalize Pubkey.ofBytes? (B.extract (near t instr i + 40) (near t instr i + 40 + 32)) = o
    cases o with
    | none =>
      dsimp only
      cases hr : U.canDataBeResized instr i len with
      | ok u => exact (two_data_ways K P1 hi f e1 e1' ok2 fun _ _ _ _ _ _ _ => Two.throw _).1 hr
      | error x => exact (two_data_ways K P1 hi f e1 e1' ok2 fun _ _ _ _ _ _ _ => Two.throw _).2 x hr
    | some o =>
      dsimp only
      have owner := fun V V' (P2 : Pair lag instr regions (fun k => (L k ∧ ¬ k ∈ seen) ∧ k ≠ idxOf instr i) V V') (o2 : ∀ k, k ≠ idxOf instr i → V'.accounts[k]? = U'.accounts[k]? ∧ V.accounts[k]? = U.accounts[k]?)
        (e2' : V'.accounts[idxOf instr i]? = some { a' with lamports := lam, data := sized a'.data len }) (k2 : Kin U' V') (ow : len = a'.data.size ∨ (U'.programKey? instr = some a'.owner ∧ Writes instr (idxOf instr i))) =>
        Two.weaken (R' := fun u v U U' => u = .yield (n1, seen.push (idxOf instr i)) ∧ v = .yield (n2, seen.push (idxOf instr i)) ∧ Pair lag instr regions (fun k => (L k ∧ ¬ k ∈ seen) ∧ k ≠ idxOf instr i) U U' ∧
          (∀ k, k ≠ idxOf instr i → U'.accounts[k]? = T'.accounts[k]? ∧ U.accounts[k]? = T.accounts[k]?) ∧ Kin T' U' ∧ ∃ y, U'.accounts[idxOf instr i]? = some y ∧ Tame (T'.programKey? instr) (Writes instr (idxOf instr i)) a' y)
          (two_owner (T' := T') (Tₒ := T) P2 hi e2' (fun h => h.2 rfl) (fun k ne => both (o2 k ne) (o1 k ne)) o n1 n2 (seen.push (idxOf instr i))) fun _ _ _ _ ⟨q1, q2, q3, q4, k3, y, q5, q6⟩ =>
          ⟨q1, q2, q3, q4, (k1.trans k2).trans k3, y, q5, (Tame.sized lam ok2 (by rw [← k1.program instr]; exact ow)).trans (by rw [← (k1.trans k2).program instr]; exact q6)⟩
      cases hr : U.canDataBeResized instr i len with
      | ok u => exact (two_data_ways K P1 hi f e1 e1' ok2 owner).1 hr
      | error x => exact (two_data_ways K P1 hi f e1 e1' ok2 owner).2 x hr
  obtain ⟨rfl, rfl, P3, o3, k3, y, hy, ty⟩ := q
  have new : ¬ idxOf instr i ∈ seen := fun h => known.1 (Array.contains_iff_mem.2 h) f
  subst hn; subst hn'
  refine ⟨seen.push (idxOf instr i), ?_, ?_, ⟨?_, fun k => ?_, fun j h1 h2 f' => ?_, fun k no => ?_, G.kin.trans k3, fun k x z hx hz => ?_⟩⟩
  · rw [nx]
    unfold maxPermittedDataIncrease
    simp only [show AlignedRecord.rentEpochSize = 8 from rfl, show bpfAlignOfU128 = 8 from rfl]
    congr 2
    omega
  · rw [cx]
    simp only [show AlignedRecord.rentEpochSize = 8 from rfl, show bpfAlignOfU128 = 8 from rfl, Nat.add_assoc]
  · have : (fun k => (L k ∧ ¬ k ∈ seen) ∧ k ≠ idxOf instr i) = fun k => L k ∧ ¬ k ∈ seen.push (idxOf instr i) := by
      funext k; simp only [Array.mem_push, not_or, and_assoc, ne_eq]
    rw [← this]; exact P3
  · rw [Array.mem_push, G.seen]
    constructor
    · rintro (⟨j, h, q⟩ | h)
      · exact ⟨j, by omega, q⟩
      · exact ⟨i, by omega, f, h.symm⟩
    · rintro ⟨j, h, q1, q2⟩
      by_cases c : j = i
      · subst c; exact .inr q2.symm
      · exact .inl ⟨j, by omega, q1, q2⟩
  · obtain ⟨x, hx, dx⟩ := G.data j (by omega) h2 f'
    refine ⟨x, ?_, dx⟩
    rw [(o3 _ fun c => by have := fresh_one K.few h2 hi f' f c; omega).1]; exact hx
  · simp only [Array.mem_push, not_or] at no
    exact both (o3 k no.2) (G.rest k no.1)
  · by_cases c : k = idxOf instr i
    · subst c
      rw [← (G.rest _ new).1, e'] at hx; rw [hy] at hz
      cases hx; cases hz
      rw [← G.kin.program instr]; exact ty
    · rw [(o3 k c).1] at hz; exact G.tame k x z hx hz

/-- **All of them.** -/
theorem read_all {t B₀ B₀' : TxnCtx} (K : Known T₀ instr regions metas) {cfg cfg' : SerializeCfg} (hc : cfg.vasAdjust = false) (hv : cfg'.vasAdjust = true) (hd : cfg'.directMapping = true) (res : Resolves t instr) {D : Nat → ByteArray} {B C : ByteArray}
    (E : Ended t instr D B C) {pre pre' : Array Nat} (hp : ∀ j, j < instr.accounts.size → pre.getD j 0 = legacyPreLen t instr j) (hp' : ∀ j, j < instr.accounts.size → pre'.getD j 0 = legacyPreLen t instr j)
    (G : Reading lag instr regions B₀ B₀' L D 0 #[] T T') : Two (abiV1 cfg instr pre B) (abiV1 cfg' instr pre' C) T T' fun _ _ U U' => ∃ seen, Reading lag instr regions B₀ B₀' L D instr.accounts.size seen U U' := by
  have loop : ∀ (n i : Nat) (seen : Array Nat) (U U' : TxnCtx), i + n = instr.accounts.size → Reading lag instr regions B₀ B₀' L D i seen U U' →
      Two (forIn (List.range' i n) (near t instr i, seen) (abiV1Step cfg instr pre B)) (forIn (List.range' i n) (compact instr i, seen) (abiV1Step cfg' instr pre' C)) U U' fun _ _ V V' => ∃ seen, Reading lag instr regions B₀ B₀' L D instr.accounts.size seen V V' := by
    intro n
    induction n with
    | zero => intro i seen U U' h g; simp only [Nat.add_zero] at h; subst h; exact Two.pure ⟨_, g⟩
    | succ n ih =>
      intro i seen U U' h g
      rw [List.range'_succ, List.forIn_cons, List.forIn_cons]
      refine (read_one K hc hv hd res E hp hp' (by omega) g).bind fun u v V V' q => ?_
      obtain ⟨seen', rfl, rfl, g'⟩ := q
      exact ih (i + 1) seen' V V' (by omega) g'
  unfold abiV1
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  have n0 : near t instr 0 = 8 := by unfold near; rw [legacyPre_size]; rfl
  have := loop instr.accounts.size 0 #[] T T' (by omega) G
  rw [n0, show compact instr 0 = 8 from by rw [compact]] at this
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  exact Two.bind this fun _ _ U U' q => Two.pure (R := fun _ _ U U' => ∃ seen, Reading lag instr regions B₀ B₀' L D instr.accounts.size seen U U') q

end
end SolanaLift.Layout
