-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Settled
import SolanaLift.Cpi.Join

/-!
# What is so of all accounts while programs run

`Sane`: no account is longer than one may be; an executable one is a loader's; and the runtime's own account of the instructions says which one is running. The runtime sees to the first, no program but a loader can undo the second, and
the third is of an account that no program owns. `Follows`: when an instruction goes through today, it does in the older layout, and leaves the same.
-/

namespace SolanaLift.Layout
open Svm Svm.Sys SolanaLift.Refine SolanaLift.Path
open Cpi (exec)

set_option autoImplicit false
attribute [local irreducible] near

/-- The owners whose accounts are the runtime's: no program that runs on the machine has one of these keys. -/
def Keeper (o : Pubkey) : Prop := o ∈ [Pubkey.nativeLoader, Pubkey.bpfLoaderDeprecated, Pubkey.bpfLoader, Pubkey.bpfLoaderUpgradeable, Pubkey.loaderV4, Pubkey.sysvarOwner]

/-- What is so of all accounts, today. -/
structure Sane (T : TxnCtx) : Prop where
  sizes : ∀ (k : Nat) (x : Account), T.accounts[k]? = some x → x.data.size ≤ maxPermittedDataLength
  flagged : ∀ (k : Nat) (x : Account), T.accounts[k]? = some x → x.executable = true → Keeper x.owner
  told : ∀ (k : Nat) (x : Account), T.keys.findIdx? (· = Pubkey.sysvarInstructions) = some k → T.accounts[k]? = some x → Keeper x.owner ∧ (2 ≤ x.data.size → storeLE x.data (x.data.size - 2) (T.currentIdx % 65536) 2 = x.data)

theorem Sane.same {T U : TxnCtx} (h : Sane T) (a : U.accounts = T.accounts) (k : U.keys = T.keys) (c : U.currentIdx = T.currentIdx) : Sane U :=
  ⟨by rw [a]; exact h.sizes, by rw [a]; exact h.flagged, by rw [a, k, c]; exact h.told⟩

/-- A program that has none of the runtime's keys keeps that. -/
theorem Sane.tame {T U : TxnCtx} (h : Sane T) (kin : Kin T U) {prog : Option Pubkey} {w : Nat → Prop} (no : ∀ p, prog = some p → ¬ Keeper p) (t : ∀ (k : Nat) (x y : Account), T.accounts[k]? = some x → U.accounts[k]? = some y → Tame prog (w k) x y) : Sane U := by
  have back : ∀ (k : Nat) (y : Account), U.accounts[k]? = some y → ∃ x, T.accounts[k]? = some x := fun k y hy => ⟨_, Array.getElem?_eq_getElem (by rw [← kin.size]; exact (Array.getElem?_eq_some_iff.1 hy).1)⟩
  have kept : ∀ (k : Nat) (x y : Account), T.accounts[k]? = some x → U.accounts[k]? = some y → Keeper x.owner → y.data = x.data ∧ y.owner = x.owner := fun k x y hx hy kp => (t k x y hx hy).owned.resolve_right fun e => no _ e.1 kp
  refine ⟨fun k y hy => ?_, fun k y hy e => ?_, fun k y hk hy => ?_⟩
  · obtain ⟨x, hx⟩ := back k y hy
    rcases (t k x y hx hy).size with s | s
    · rw [s]; exact h.sizes k x hx
    · exact s
  · obtain ⟨x, hx⟩ := back k y hy
    have kp := h.flagged k x hx ((t k x y hx hy).flag.symm.trans e)
    rw [(kept k x y hx hy kp).2]; exact kp
  · rw [kin.keys] at hk
    obtain ⟨x, hx⟩ := back k y hy
    obtain ⟨kp, m⟩ := h.told k x hk hx
    obtain ⟨d, o⟩ := kept k x y hx hy kp
    rw [o, d, kin.current]; exact ⟨kp, m⟩

/-- What is executable, and what may not be written, stays as it is. -/
theorem Tame.rests {instr : InstrInfo} {prog : Option Pubkey} {k : Nat} {x y : Account} (t : Tame prog (Writes instr k) x y) (no : ∀ p, prog = some p → ¬ Keeper p) (c : Writes instr k → Keeper x.owner) : y.data = x.data ∧ y.owner = x.owner ∧ y.executable = x.executable := by
  obtain ⟨a, b⟩ := t.owned.resolve_right fun e => no _ e.1 (c e.2)
  exact ⟨a, b, t.flag⟩

/-- No account's region is longer than an account may be. -/
def Roomy (regions : Array RegionDesc) (b : Memory) : Prop := ∀ (k : Nat) (d : RegionDesc) (r : InputRegion) (j : Nat), regions[k]? = some d → b.input[k]? = some r → d.account = some j → r.data.size ≤ maxPermittedDataLength

theorem Roomy.step {regions : Array RegionDesc} {b b' : Memory} (h : Roomy regions b) (g : Grown b b') : Roomy regions b' := fun k d r j hd hr ha => by
  have hk : k < b.input.size := by rw [← g.count]; exact (Array.getElem?_eq_some_iff.1 hr).1
  have hb := Array.getElem?_eq_getElem hk
  rcases g.bound k _ r hb hr with e | e
  · rw [e]; exact h k d _ j hd hb ha
  · exact e

section
variable {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {lag : Nat} {amb L : Nat → Prop} {T T' T₀ : TxnCtx} {a b : Memory}

/-- **When the runtime looks**, an account has what its region has, and the program may change the same ones as before. -/
theorem Worlds.looked (K : Known T₀ instr regions metas) (W : Worlds lag T₀ instr regions amb T T' a b) (n : regions.size = b.input.size) :
    (∀ j m h d (r : InputRegion) (x : Account), j < instr.accounts.size → Fresh instr j → Placed T₀ instr regions j m h d → b.input[m + 1]? = some r → (pullAccounts regions instr T' b).accounts[idxOf instr j]? = some x →
      r.data = x.data ∧ (pullAccounts regions instr T' b).canDataBeChanged instr j = T'.canDataBeChanged instr j) ∧
    Kin T' (pullAccounts regions instr T' b) ∧
    (Roomy regions b → ∀ (k : Nat) (x y : Account), T'.accounts[k]? = some x → (pullAccounts regions instr T' b).accounts[k]? = some y → Tame (T'.programKey? instr) (Writes instr k) x y) := by
  have I := W.pulled K n
  generalize pullAccounts regions instr T' b = U at I
  obtain ⟨f1, -, -, -, f5, -, -, f8⟩ := I.fields
  refine ⟨fun j m h d r x hj fj p hr hx => ?_, ⟨f1, f5, f8⟩, fun room k x y hx hy => ?_⟩
  · obtain ⟨r', a', hr', ha, -⟩ := W.region j m h d hj fj p
    rw [hr] at hr'; cases hr'
    have := I.done j m h d r a' hj fj p hr ha
    rw [ite_eq_left (Array.getElem?_eq_some_iff.1 p.data).1, hx] at this
    cases this
    refine ⟨rfl, ?_⟩
    rw [change_eq hj hx, change_eq hj ha]; simp only [TxnCtx.programKey?, f1]
  · by_cases c : ∃ j, j < instr.accounts.size ∧ Fresh instr j ∧ idxOf instr j = k
    · obtain ⟨j, hj, fj, rfl⟩ := c
      obtain ⟨m, h, d, p, -⟩ := K.table.placed j hj fj
      obtain ⟨r, a', hr, ha, w, nw, -⟩ := W.region j m h d hj fj p
      have := I.done j m h d r a' hj fj p hr ha
      rw [ite_eq_left (Array.getElem?_eq_some_iff.1 p.data).1, hy] at this
      rw [hx] at ha; cases ha; cases this
      refine ⟨rfl, .inr (room _ d r j p.data hr p.dataOf.2.1), ?_⟩
      cases hw : r.writable with
      | false => exact .inl ⟨nw hw, rfl⟩
      | true =>
        rw [hw] at w
        cases hc : T'.canDataBeChanged instr j with
        | error e => rw [hc] at w; cases w
        | ok u => exact .inr ⟨owned_key hj hx (TxnCtx.canDataBeChanged_ok hc).2, j, hj, (TxnCtx.canDataBeChanged_ok hc).1, rfl⟩
    · rw [I.rest k fun j hj fj e => c ⟨j, hj, fj, e⟩, hx] at hy
      cases hy; exact .refl _ _ _

/-- The older runtime counts no more growth than today's. -/
theorem Pair.behind (K : Known T₀ instr regions metas) (P : Pair lag instr regions L T T') : T.resizeDelta ≤ T'.resizeDelta := by
  have le : tableSum instr regions T ≤ tableSum instr regions T' := by
    refine sum_le _ fun d hd => ?_
    cases hc : d.account with
    | none => exact Nat.le_refl _
    | some j =>
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hd
      rw [Array.getElem?_toList] at hk
      rcases K.table.of_ k d hk with y | ⟨j', m, h, hj, fj, -, p, -⟩
      · rw [y.2.1] at hc; cases hc
      · obtain rfl : j' = j := by have := p.dataOf.2.1; rw [hc] at this; exact (Option.some.inj this).symm
        exact P.grown j' hj fj
  have := P.count
  omega

end

/-! ## An instruction that goes through -/

/-- The instruction's accounts are there, a byte can name each, and its data is no longer than data may be: a transaction has less than 2 KB in all, and an invocation at most 10. -/
structure Named (T : TxnCtx) (instr : InstrInfo) : Prop where
  few : ∀ j, j < instr.accounts.size → idxOf instr j < 256
  there : Resolves T instr
  data : instr.data.size ≤ 10240

/-- What an instruction leaves, `o` in the older layout and `o'` today: `U` and `U'` are the accounts before, which differ in the data of those in `L`. -/
structure Followed (instr : InstrInfo) (L : Nat → Prop) (U U' : TxnCtx) (o o' : InstrOutcome) : Prop where
  result : o.result = .ok ()
  cu : o.cu = o'.cu
  tables : Tables L o.txn o'.txn
  kin : Kin U' o'.txn
  slack : o'.txn.resizeDelta - o.txn.resizeDelta = U'.resizeDelta - U.resizeDelta
  cap : o'.txn.resizeDelta ≤ maxAccountDataAllocsPerTxn
  /-- An account that it could not write has its data and its owner afterwards, and so has an executable one. -/
  still : ∀ k, (Writes instr k → ∃ x, U'.accounts[k]? = some x ∧ x.executable = true) → Rests U' o'.txn k
  /-- The older runtime does nothing to an account that was not given to it. -/
  rest : ∀ k, (∀ j, j < instr.accounts.size → idxOf instr j ≠ k) → o.txn.accounts[k]? = U.accounts[k]?
  sane : Sane o'.txn

/-- **What goes through today goes through in the older layout, and leaves the same**, unless `Out` holds of the instruction. In the older layout the accounts in `L` have older data: they are of programs that wait for this one, and are not
given to it, and none is the runtime's. -/
def Follows (Out : TxnCtx → InstrInfo → Nat → Prop) (invoke invoke' : Invoker) : Prop :=
  ∀ (L : Nat → Prop) (instr : InstrInfo) (cu : Nat) (U U' : TxnCtx), Tables L U U' → (∀ j, j < instr.accounts.size → ¬ L (idxOf instr j)) → (∀ (k : Nat) (x : Account), L k → U'.accounts[k]? = some x → ¬ Keeper x.owner) → U.resizeDelta ≤ U'.resizeDelta → U'.resizeDelta ≤ maxAccountDataAllocsPerTxn → Sane U' → Named U' instr →
    (invoke' U' instr cu).result = .ok () → Out U' instr cu ∨ Followed instr L U U' (invoke U instr cu) (invoke' U' instr cu)

#assert_std_axioms Sane.tame Worlds.looked Pair.behind
end SolanaLift.Layout
