-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Programs

/-!
# The System program goes through in the older layout when it does today

It reads and changes accounts alone that the instruction names, and of those the two tables have the same. They differ in what they count of the accounts' growth, where the older one is behind, so what is refused there for growth is refused today.
`Twin m`: from tables that differ so, when `m` goes through today it does in the older layout, with the same result, and the tables differ so again. `system_follows`: that of every instruction of the System program.
-/

namespace SolanaLift.Layout
open Svm SolanaLift.Refine

set_option autoImplicit false

/-- **The two tables while a builtin runs**: `B` and `B'` are they when it began. -/
structure Bond (lag : Nat) (instr : InstrInfo) (L : Nat → Prop) (B B' T T' : TxnCtx) : Prop where
  tables : Tables L T T'
  slack : T.resizeDelta + lag = T'.resizeDelta
  cap : T'.resizeDelta ≤ maxAccountDataAllocsPerTxn
  kin : Kin B' T'
  tame : ∀ (k : Nat) (x y : Account), B'.accounts[k]? = some x → T'.accounts[k]? = some y → Tame (B'.programKey? instr) (Writes instr k) x y
  rest : ∀ k, (∀ j, j < instr.accounts.size → idxOf instr j ≠ k) → T.accounts[k]? = B.accounts[k]?

section
variable {lag : Nat} {instr : InstrInfo} {L : Nat → Prop} {B B' T T' : TxnCtx}

/-- An account that the instruction names is the same in both. -/
theorem Tables.same_acct (h : Tables L T T') {k : Nat} (no : ¬ L k) : T.accounts[k]? = T'.accounts[k]? := by
  cases hx' : T'.accounts[k]? with
  | none => exact Array.getElem?_eq_none (by rw [h.size]; exact Array.getElem?_eq_none_iff.1 hx')
  | some x' =>
    obtain ⟨x, hx⟩ := h.get hx'
    obtain ⟨g1, g2, g3, g4⟩ := h.acct _ _ _ hx hx'
    have g5 := g4 no
    clear g4
    rw [hx]; cases x; cases x'; simp only at g1 g2 g3 g5; subst g1; subst g2; subst g3; subst g5; rfl

theorem instrAcct_named {i k : Nat} {x : Account} (h : T.instrAcct? instr i = some (k, x)) : i < instr.accounts.size ∧ k = idxOf instr i ∧ T.accounts[idxOf instr i]? = some x := by
  have hi : i < instr.accounts.size := by
    rcases Nat.lt_or_ge i instr.accounts.size with h' | h'
    · exact h'
    · simp [TxnCtx.instrAcct?, Array.getElem?_eq_none h'] at h
  rw [instrAcct_eq hi] at h
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 h
  cases e; exact ⟨hi, rfl, hy⟩

theorem instrAcct_same (h : Tables L T T') (away : ∀ j, j < instr.accounts.size → ¬ L (idxOf instr j)) (i : Nat) : T.instrAcct? instr i = T'.instrAcct? instr i := by
  rcases Nat.lt_or_ge i instr.accounts.size with hi | hi
  · rw [instrAcct_eq hi, instrAcct_eq hi, h.same_acct (away i hi)]
  · simp [TxnCtx.instrAcct?, Array.getElem?_eq_none hi]

/-- The same store in both. -/
theorem Bond.store (b : Bond lag instr L B B' T T') {i : Nat} {x y : Account} (hi : i < instr.accounts.size) (hx' : T'.accounts[idxOf instr i]? = some x) (hx : T.accounts[idxOf instr i]? = some x) (d : Int)
    (cap : T'.resizeDelta + d ≤ maxAccountDataAllocsPerTxn) (t : Tame (T'.programKey? instr) (Writes instr (idxOf instr i)) x y) :
    Bond lag instr L B B' ({ T with resizeDelta := T.resizeDelta + d }.setAccount (idxOf instr i) y) ({ T' with resizeDelta := T'.resizeDelta + d }.setAccount (idxOf instr i) y) := by
  refine ⟨b.tables.set hx hx' _ _ ⟨rfl, rfl, rfl, fun _ => rfl⟩, ?_, cap, b.kin.trans ⟨rfl, rfl, by simp [TxnCtx.setAccount]⟩, fun k u v hu hv => ?_, fun k no => ?_⟩
  · have := b.slack
    show T.resizeDelta + d + _ = T'.resizeDelta + d
    omega
  · rw [set_get (T := { T' with resizeDelta := T'.resizeDelta + d }) hx'] at hv
    split at hv
    · rename_i c; subst c; cases hv
      exact (b.tame _ _ _ hu hx').trans (by rw [← b.kin.program instr]; exact t)
    · exact b.tame k u v hu hv
  · rw [set_get (T := { T with resizeDelta := T.resizeDelta + d }) hx, ite_eq_right (no i hi)]
    exact b.rest k no

theorem Bond.store_same (b : Bond lag instr L B B' T T') {i : Nat} {x y : Account} (hi : i < instr.accounts.size) (hx' : T'.accounts[idxOf instr i]? = some x) (hx : T.accounts[idxOf instr i]? = some x)
    (t : Tame (T'.programKey? instr) (Writes instr (idxOf instr i)) x y) : Bond lag instr L B B' (T.setAccount (idxOf instr i) y) (T'.setAccount (idxOf instr i) y) := by
  have h := b.store hi hx' hx 0 (by have := b.cap; omega) t
  simpa using h

/-! ## The four changes that a builtin makes -/

theorem writes_owned {i : Nat} {x : Account} (hi : i < instr.accounts.size) (hx : T.accounts[idxOf instr i]? = some x) (h : TxnCtx.isWritableIdx instr i = true ∧ T.isOwnedByCurrentProgram instr i = true) : T.programKey? instr = some x.owner ∧ Writes instr (idxOf instr i) :=
  ⟨owned_key hi hx h.2, i, hi, h.1, rfl⟩

/-- What a change of the accounts needs: gone through today, it goes through in the older layout. -/
def Moved (lag : Nat) (instr : InstrInfo) (L : Nat → Prop) (F : TxnCtx → Except InstrError TxnCtx) : Prop :=
  ∀ B B' T T' U', Bond lag instr L B B' T T' → F T' = .ok U' → ∃ U, F T = .ok U ∧ Bond lag instr L B B' U U'

variable (away : ∀ j, j < instr.accounts.size → ¬ L (idxOf instr j))
include away

theorem Bond.owned (b : Bond lag instr L B B' T T') (i : Nat) : T.isOwnedByCurrentProgram instr i = T'.isOwnedByCurrentProgram instr i := by
  unfold TxnCtx.isOwnedByCurrentProgram; rw [instrAcct_same b.tables away i, b.tables.program]

theorem Bond.change (b : Bond lag instr L B B' T T') (i : Nat) : T.canDataBeChanged instr i = T'.canDataBeChanged instr i := by
  have e : T.instrAccount? instr i = T'.instrAccount? instr i := by
    unfold TxnCtx.instrAccount?
    rcases Nat.lt_or_ge i instr.accounts.size with hi | hi
    · have := b.tables.same_acct (away i hi)
      simp only [idxOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at this
      simp only [Array.getElem?_eq_getElem hi, Option.bind_some, this]
    · simp [Array.getElem?_eq_none hi]
  unfold TxnCtx.canDataBeChanged; rw [e, b.tables.program]

theorem moved_lamports (i n : Nat) : Moved lag instr L (fun t => t.setLamports instr i n) := fun B B' T T' U' b h => by
  cases ia' : T'.instrAcct? instr i with
  | none => simp [TxnCtx.setLamports, ia', bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | some p =>
    obtain ⟨k, x⟩ := p
    have ia := (instrAcct_same b.tables away i).trans ia'
    obtain ⟨hi, rfl, hx'⟩ := instrAcct_named ia'
    obtain ⟨-, -, hx⟩ := instrAcct_named ia
    have e := (TxnCtx.setLamports_ok ia' h).2.2
    simp only [TxnCtx.setLamports, ia, ia', b.owned away i] at h ⊢
    split at h
    · cases h
    · rename_i c1
      split at h
      · cases h
      · rename_i c2
        rw [ite_eq_right c1, ite_eq_right c2]
        split at h
        · rename_i c3; cases h; rw [ite_eq_left c3]; exact ⟨T, rfl, b⟩
        · rename_i c3; cases h; rw [ite_eq_right c3]
          exact ⟨_, rfl, b.store_same hi hx' hx ⟨rfl, .inl rfl, .inl ⟨rfl, rfl⟩⟩⟩

theorem moved_owner (i : Nat) (o : Pubkey) : Moved lag instr L (fun t => t.setOwner instr i o) := fun B B' T T' U' b h => by
  cases ia' : T'.instrAcct? instr i with
  | none => simp [TxnCtx.setOwner, ia', bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | some p =>
    obtain ⟨k, x⟩ := p
    have ia := (instrAcct_same b.tables away i).trans ia'
    obtain ⟨hi, rfl, hx'⟩ := instrAcct_named ia'
    obtain ⟨-, -, hx⟩ := instrAcct_named ia
    have ow := TxnCtx.setOwner_ok ia' h
    have ow := writes_owned hi hx' ⟨ow.2.1, ow.1⟩
    simp only [TxnCtx.setOwner, ia, ia', b.owned away i] at h ⊢
    split at h
    · cases h
    · rename_i c1
      split at h
      · cases h
      · rename_i c2
        split at h
        · cases h
        · rename_i c3
          rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
          split at h
          · rename_i c4; cases h; rw [ite_eq_left c4]; exact ⟨T, rfl, b⟩
          · rename_i c4; cases h; rw [ite_eq_right c4]
            exact ⟨_, rfl, b.store_same hi hx' hx ⟨rfl, .inl rfl, .inr ow⟩⟩

theorem moved_length (i n : Nat) : Moved lag instr L (fun t => t.setDataLength instr i n) := fun B B' T T' U' b h => by
  cases ia' : T'.instrAcct? instr i with
  | none => simp [TxnCtx.setDataLength, TxnCtx.canDataBeResized, ia', bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | some p =>
    obtain ⟨k, x⟩ := p
    have ia := (instrAcct_same b.tables away i).trans ia'
    obtain ⟨hi, rfl, hx'⟩ := instrAcct_named ia'
    obtain ⟨-, -, hx⟩ := instrAcct_named ia
    have ow := writes_owned hi hx' (TxnCtx.setDataLength_ok h).2
    have sl := b.slack
    simp only [TxnCtx.setDataLength, TxnCtx.canDataBeResized, ia, ia', b.change away i, bind, Except.bind] at h ⊢
    by_cases c1 : n > maxPermittedDataLength
    · simp [c1, throw, throwThe, MonadExceptOf.throw] at h
    by_cases c2 : T'.resizeDelta + ((n : Int) - x.data.size) > maxAccountDataAllocsPerTxn
    · simp [c1, c2, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
    have c3 : ¬ T.resizeDelta + ((n : Int) - x.data.size) > maxAccountDataAllocsPerTxn := by omega
    simp only [c1, c2, c3, ite_false, pure, Except.pure] at h ⊢
    cases hc : T'.canDataBeChanged instr i with
    | error e => rw [hc] at h; cases h
    | ok u =>
      rw [hc] at h
      dsimp only at h ⊢
      split at h
      · rename_i c4; cases h; rw [ite_eq_left c4]; exact ⟨T, rfl, b⟩
      · rename_i c4; cases h; rw [ite_eq_right c4]
        refine ⟨_, rfl, b.store hi hx' hx _ (by omega) ⟨rfl, .inr ?_, .inr ow⟩⟩
        show (SolanaLift.Layout.sized x.data n).size ≤ _
        rw [sized_size]; omega

theorem moved_write (i off : Nat) (z : ByteArray) : Moved lag instr L (fun t => t.writeDataAt instr i off z) := fun B B' T T' U' b h => by
  simp only [TxnCtx.writeDataAt, b.change away i, bind, Except.bind] at h ⊢
  cases hc : T'.canDataBeChanged instr i with
  | error e => rw [hc] at h; cases h
  | ok u =>
    rw [hc] at h
    dsimp only at h ⊢
    cases ia' : T'.instrAcct? instr i with
    | none => simp [ia', throw, throwThe, MonadExceptOf.throw] at h
    | some p =>
      obtain ⟨k, x⟩ := p
      have ia := (instrAcct_same b.tables away i).trans ia'
      obtain ⟨hi, rfl, hx'⟩ := instrAcct_named ia'
      obtain ⟨-, -, hx⟩ := instrAcct_named ia
      simp only [ia, ia'] at h ⊢
      split at h
      · cases h
      · rename_i c
        cases h; rw [ite_eq_right c]
        have sz : (z.copySlice 0 x.data off z.size).size = x.data.size := (Cpi.size_copy z x.data off (by omega)).trans (by omega)
        exact ⟨_, rfl, b.store_same hi hx' hx ⟨rfl, .inl sz, .inr (writes_owned hi hx' (TxnCtx.canDataBeChanged_ok hc))⟩⟩

end

/-! ## Its instructions -/

/-- `m`, gone through today, goes through in the older layout, with the same result. -/
def Twin (lag : Nat) (instr : InstrInfo) (L : Nat → Prop) {α : Type} (m : System.M α) : Prop :=
  ∀ B B' T T' v s', Bond lag instr L B B' T T' → m.run.run (T', instr) = (.ok v, s') → ∃ U U', s' = (U', instr) ∧ m.run.run (T, instr) = (.ok v, (U, instr)) ∧ Bond lag instr L B B' U U'

namespace Twin
variable {lag : Nat} {instr : InstrInfo} {L : Nat → Prop} {α β : Type}

theorem run_bind (m : System.M α) (f : α → System.M β) (s : TxnCtx × InstrInfo) : (m >>= f).run.run s = match m.run.run s with | (.ok a, s') => (f a).run.run s' | (.error e, s') => (.error e, s') := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases m.run.run s with ⟨r, s'⟩
  cases r <;> rfl

theorem run_instr (T : TxnCtx) : System.instr.run.run (T, instr) = (.ok instr, (T, instr)) := rfl
theorem run_txn (T : TxnCtx) : System.txn.run.run (T, instr) = (.ok T, (T, instr)) := rfl

theorem pure (a : α) : Twin lag instr L (Pure.pure a : System.M α) := fun _ _ T T' _ _ b h => by cases h; exact ⟨T, T', rfl, rfl, b⟩
theorem throw (e : InstrError) : Twin lag instr L (MonadExcept.throw e : System.M α) := fun _ _ _ _ _ _ _ h => by cases h
theorem custom (c : U32) : Twin lag instr L (System.custom c : System.M α) := throw _
theorem bind {m : System.M α} {f : α → System.M β} (h : Twin lag instr L m) (hf : ∀ a, Twin lag instr L (f a)) : Twin lag instr L (m >>= f) := fun B B' T T' v s' b e => by
  rw [run_bind] at e
  rcases hm : m.run.run (T', instr) with ⟨r, s1⟩
  rw [hm] at e
  cases r with
  | error x => cases e
  | ok a =>
    obtain ⟨U, U', rfl, h1, b1⟩ := h B B' T T' a s1 b hm
    obtain ⟨V, V', e1, h2, b2⟩ := hf a B B' U U' v s' b1 e
    exact ⟨V, V', e1, by rw [run_bind, h1]; exact h2, b2⟩
theorem ite {c : Prop} [Decidable c] {x y : System.M α} (h : Twin lag instr L x) (h' : Twin lag instr L y) : Twin lag instr L (if c then x else y) := by split <;> assumption
theorem throw_bind (e : InstrError) (f : α → System.M β) : Twin lag instr L ((MonadExcept.throw e : System.M α) >>= f) := fun _ _ _ _ _ _ _ h => by cases h

/-- What only looks, and sees the same. -/
theorem looks {m : System.M α} (F : TxnCtx → Except InstrError α) (hm : ∀ T, m.run.run (T, instr) = (F T, (T, instr))) (same : ∀ B B' T T', Bond lag instr L B B' T T' → F T = F T') : Twin lag instr L m := fun B B' T T' v s' b h => by
  rw [hm] at h
  exact ⟨T, T', (Prod.mk.inj h).2.symm, by rw [hm, same B B' T T' b, (Prod.mk.inj h).1], b⟩

theorem instr_ : Twin lag instr L System.instr := looks (fun _ => .ok instr) (fun _ => rfl) fun _ _ _ _ _ => rfl

/-- One of the four changes. -/
theorem lift {F : TxnCtx → InstrInfo → Except InstrError TxnCtx} (h : Moved lag instr L fun t => F t instr) : Twin lag instr L (System.lift F) := fun B B' T T' v s' b e => by
  have r : ∀ T : TxnCtx, (System.lift F).run.run (T, instr) = match F T instr with | .ok U => (.ok (), (U, instr)) | .error x => (.error x, (T, instr)) := fun T => by
    unfold System.lift
    rw [run_bind, run_txn]
    dsimp only
    rw [run_bind, run_instr]
    dsimp only
    cases F T instr <;> rfl
  rw [r] at e
  cases hf : F T' instr with
  | error x => rw [hf] at e; cases e
  | ok U' =>
    rw [hf] at e
    obtain ⟨U, h1, h2⟩ := h B B' T T' U' b hf
    cases e
    exact ⟨U, U', rfl, by rw [r, show F T instr = .ok U from h1], h2⟩

variable (away : ∀ j, j < instr.accounts.size → ¬ L (idxOf instr j))

theorem keyAt (i : Nat) : Twin lag instr L (System.keyAt i) :=
  looks (fun T => match instr.accounts[i]? with | none => .error .missingAccount | some ia => match T.keys[ia.indexInTxn]? with | none => .error .missingAccount | some k => .ok k)
    (fun T => by
      unfold System.keyAt
      rw [run_bind, run_instr]
      dsimp only
      cases instr.accounts[i]? with
      | none => rfl
      | some ia =>
        dsimp only
        rw [run_bind, run_txn]
        dsimp only
        cases T.keys[ia.indexInTxn]? <;> rfl)
    fun _ _ _ _ b => by rw [b.tables.keys]

theorem requireAccts (n : Nat) : Twin lag instr L (System.requireAccts n) := bind instr_ fun _ => ite (throw _) (pure _)
theorem isSigner (i : Nat) : Twin lag instr L (System.isSigner i) := by
  unfold System.isSigner
  refine bind instr_ fun x => ?_
  cases x.accounts[i]? with
  | none => exact throw _
  | some _ => exact pure _
theorem anySigned (k : Pubkey) : Twin lag instr L (System.anySigned k) :=
  looks (fun T => .ok (instr.accounts.any fun ia => ia.isSigner && T.keys[ia.indexInTxn]? == some k)) (fun _ => rfl) fun _ _ _ _ b => by rw [b.tables.keys]

include away in
theorem acctAt (i : Nat) : Twin lag instr L (System.acctAt i) :=
  looks (fun T => match T.instrAcct? instr i with | none => .error .missingAccount | some (_, a) => .ok a)
    (fun T => by
      unfold System.acctAt
      rw [run_bind, run_txn]
      dsimp only
      rw [run_bind, run_instr]
      dsimp only
      cases T.instrAcct? instr i <;> rfl)
    fun _ _ _ _ b => by rw [instrAcct_same b.tables away i]

include away in
theorem setLamports (i n : Nat) : Twin lag instr L (System.setLamports i n) := lift (moved_lamports away i n)
include away in
theorem checkedAdd (i n : Nat) : Twin lag instr L (System.checkedAdd i n) := bind (acctAt away i) fun _ => ite (throw_bind _ _) (setLamports away _ _)
include away in
theorem checkedSub (i n : Nat) : Twin lag instr L (System.checkedSub i n) := bind (acctAt away i) fun _ => ite (throw_bind _ _) (setLamports away _ _)

theorem verifySeedAddress (e b : Pubkey) (s : ByteArray) (o : Pubkey) : Twin lag instr L (System.verifySeedAddress e b s o) := by
  unfold System.verifySeedAddress System.createWithSeed
  refine bind ?_ fun _ => ite (custom _) (pure _)
  cases System.addressWithSeed b s o with
  | ok k => exact pure _
  | error x => exact throw _
theorem createWithSeed (b : Pubkey) (s : ByteArray) (o : Pubkey) : Twin lag instr L (System.createWithSeed b s o) := by
  unfold System.createWithSeed
  cases System.addressWithSeed b s o with
  | ok k => exact pure _
  | error x => exact throw _

include away in
theorem transferVerified (n i j : Nat) : Twin lag instr L (System.transferVerified n i j) :=
  bind (acctAt away i) fun _ => ite (throw_bind _ _) (ite (bind (custom _) fun _ => bind (checkedSub away _ _) fun _ => checkedAdd away _ _) (bind (checkedSub away _ _) fun _ => checkedAdd away _ _))
include away in
theorem transfer (n i j : Nat) : Twin lag instr L (System.transfer n i j) := bind (isSigner i) fun _ => ite (throw_bind _ _) (transferVerified away _ _ _)
include away in
theorem allocate (i n : Nat) (k : Pubkey) : Twin lag instr L (System.allocate i n k) := by
  unfold System.allocate
  have last : Twin lag instr L (System.lift fun t ins => t.setDataLength ins i n) := lift (moved_length away i n)
  refine bind (anySigned k) fun _ => ite (throw_bind _ _) (bind (acctAt away i) fun _ => ite (bind (custom _) fun _ => ite (bind (custom _) fun _ => last) last) (ite (bind (custom _) fun _ => last) last))
include away in
theorem assign (i : Nat) (o k : Pubkey) : Twin lag instr L (System.assign i o k) := by
  unfold System.assign
  exact bind (acctAt away i) fun _ => ite (pure _) (bind (anySigned k) fun _ => ite (throw_bind _ _) (lift (moved_owner away i o)))
include away in
theorem allocateAndAssign (i n : Nat) (o k : Pubkey) : Twin lag instr L (System.allocateAndAssign i n o k) := bind (allocate away _ _ _) fun _ => assign away _ _ _
include away in
theorem createAccount (i j n m : Nat) (o k : Pubkey) : Twin lag instr L (System.createAccount i j n m o k) := by
  unfold System.createAccount
  have last := bind (allocateAndAssign (lag := lag) away j m o k) fun _ => transfer away n i j
  exact bind (acctAt away j) fun _ => ite (bind (custom _) fun _ => last) last

theorem requireKey (i : Nat) (k : Pubkey) : Twin lag instr L (System.requireKey i k) := bind (keyAt i) fun _ => ite (throw _) (pure _)
theorem requireRecentBlockhashes (i : Nat) (env : System.Env) : Twin lag instr L (System.requireRecentBlockhashes i env) := bind (requireKey _ _) fun _ => ite (throw _) (pure _)
theorem requireRent (i : Nat) (env : System.Env) : Twin lag instr L (System.requireRent i env) := by
  unfold System.requireRent
  refine bind (requireKey _ _) fun _ => ?_
  cases env.sysvars.rent with
  | none => exact throw _
  | some r => exact pure _
include away in
theorem setNonceState (i : Nat) (s : System.NonceState) : Twin lag instr L (System.setNonceState i s) := lift (moved_write away i 0 _)
include away in
theorem decodeNonce (i : Nat) : Twin lag instr L (System.decodeNonce i) := by
  unfold System.decodeNonce
  refine bind (acctAt away i) fun a => ?_
  cases System.NonceState.decode a.data with
  | none => exact throw _
  | some s => exact pure _

/-- Straight through a program of these. -/
macro "twins" : tactic => `(tactic| repeat' first
  | with_reducible exact pure _ | with_reducible exact throw _ | with_reducible exact throw_bind _ _ | with_reducible exact custom _ | with_reducible exact instr_ | with_reducible exact keyAt _ | with_reducible exact requireAccts _ | with_reducible exact isSigner _ | with_reducible exact anySigned _ | with_reducible exact requireKey _ _ | with_reducible exact requireRecentBlockhashes _ _ | with_reducible exact requireRent _ _
  | with_reducible exact verifySeedAddress _ _ _ _ | with_reducible exact createWithSeed _ _ _
  | with_reducible exact acctAt ‹_› _ | with_reducible exact checkedAdd ‹_› _ _ | with_reducible exact checkedSub ‹_› _ _ | with_reducible exact transferVerified ‹_› _ _ _ | with_reducible exact transfer ‹_› _ _ _ | with_reducible exact allocate ‹_› _ _ _ | with_reducible exact assign ‹_› _ _ _ | with_reducible exact allocateAndAssign ‹_› _ _ _ _
  | with_reducible exact createAccount ‹_› _ _ _ _ _ _ | with_reducible exact setNonceState ‹_› _ _ | with_reducible exact decodeNonce ‹_› _
  | with_reducible refine bind ?_ fun _ => ?_ | with_reducible refine ite ?_ ?_ | (dsimp only; split))

include away in
theorem advanceNonce (env : System.Env) : Twin lag instr L (System.advanceNonce env) := by unfold System.advanceNonce; twins
include away in
theorem withdrawNonce (env : System.Env) (n : Nat) : Twin lag instr L (System.withdrawNonce env n) := by unfold System.withdrawNonce; twins
include away in
theorem initializeNonce (env : System.Env) (k : Pubkey) : Twin lag instr L (System.initializeNonce env k) := by unfold System.initializeNonce; twins
include away in
theorem authorizeNonce (k : Pubkey) : Twin lag instr L (System.authorizeNonce k) := by unfold System.authorizeNonce; twins
include away in
theorem upgradeNonce : Twin lag instr L System.upgradeNonce := by unfold System.upgradeNonce; twins

include away in
/-- **Every instruction of the System program.** -/
theorem execute (env : System.Env) (data : ByteArray) : Twin lag instr L (System.execute env data) := by
  unfold System.execute
  cases System.decode data with
  | none => exact throw _
  | some ix =>
    dsimp only
    cases ix with
    | advanceNonceAccount => exact advanceNonce away env
    | withdrawNonceAccount n => exact withdrawNonce away env n
    | initializeNonceAccount k => exact initializeNonce away env k
    | authorizeNonceAccount k => exact authorizeNonce away k
    | upgradeNonceAccount => exact upgradeNonce away
    | _ => twins

end Twin

#assert_std_axioms Twin.execute
end SolanaLift.Layout
