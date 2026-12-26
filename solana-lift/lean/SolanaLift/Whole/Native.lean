-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Statement

/-!
# Native writes of a settled ledger

A single interpreter can serve an entire ledger history. Each message names a
bank. The carried path verifies a wire packet and checks the loader policy.
An ordered message has no packet signature. Both paths read the same bank
execution for the fee and the writable images. `Safe.native_step` identifies
the transaction of a particular step in the run under a settled root.
-/

namespace SolanaLift.SolanaSquared.Whole
open Svm PanZk.Zkvm SolanaLift.SolanaSquared
open PanZk.Zkvm.SolanaSquared (Action Backend Config Exec Key L2State applyAll get statementOf)
open PanZk.Zkvm.SolanaSquared.Book (Asked Comp Dg EvItem Native Permutation Word Port stOf wide)
open Dsig.Piop

set_option autoImplicit false

/-- Distinguish the signed packet from the unsigned instructions ordered by
a queue entry before consulting the interpreter. -/
inductive NativeInput where
  | packet (raw : ByteArray)
  | ordered (t : Txn)

structure NativeSource (M : Type) where
  input : M → NativeInput
  bank : M → SlotBank
  digest : Txn → Dg
  key : Pubkey → Dg

variable {M : Type}

namespace NativeSource

/-- The wallet debit theorem needs the System program and excludes the
native loader from the admitted account list. Enforce both at admission. -/
noncomputable def packet (b : SlotBank) (raw : ByteArray) : Option Txn :=
  match Wire.verify raw with
  | .ok v =>
    match admitTxn b.toBank v.txn with
    | .ok a =>
      if Pubkey.nativeLoader ∉ a.keys ∧ (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader
      then some v.txn else none
    | .error _ => none
  | .error _ => none

theorem packet_ok {b : SlotBank} {raw : ByteArray} {t : Txn} (h : packet b raw = some t) :
    ∃ (v : Wire.VerifiedTxn raw) (a : Admitted), t = v.txn ∧ admitTxn b.toBank v.txn = .ok a ∧
      Pubkey.nativeLoader ∉ a.keys ∧ (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader := by
  unfold packet at h
  split at h <;> try contradiction
  rename_i v verified
  split at h <;> try contradiction
  rename_i a admitted
  split at h <;> try contradiction
  rename_i clean
  exact ⟨v, a, (Option.some.inj h).symm, admitted, clean⟩

variable (d : NativeSource M)

def name (p : Pubkey) : Key := wide (d.key p)

noncomputable def decode (m : M) : Option (Dg × Txn) :=
  match d.input m with
  | .packet raw => (packet (d.bank m) raw).map fun t => (d.digest t, t)
  | .ordered t => some (d.digest t, t)

noncomputable def interpreter (r : Reading) (N : Native M) : Native M :=
  { N with
    carries := fun m => match d.input m with
      | .packet _ => runNative r d.key d.decode d.bank false m
      | .ordered _ => none
    ordered := fun m => match d.input m with
      | .packet _ => none
      | .ordered _ => runNative r d.key d.decode d.bank true m }

/-- The carried premise in the whole-ledger statement follows from actual
packet verification, admission, execution and commit on the designated bank. -/
theorem carried (r : Reading) (N : Native M) :
    RunsAsSolana r d.name (d.interpreter r N) := by
  intro m tx fee items got
  cases src : d.input m with
  | ordered _ => simp [interpreter, src] at got
  | packet raw =>
    simp only [interpreter, src] at got
    obtain ⟨t, next, o, dec, _, ran, committed, _, each⟩ := runNative_ok got
    simp only [decode, src, Option.map_eq_some_iff] at dec
    obtain ⟨t', read, eq⟩ := dec
    cases eq
    obtain ⟨v, a, same, admit, loader, system⟩ := packet_ok read
    subst same
    refine ⟨raw, v, d.bank m, next, a, .executed o none, ⟨admit, ran, rfl, committed, loader, system⟩, ?_⟩
    intro k old new mem
    obtain ⟨_, p, _, _, named, pre, post⟩ := each k old new mem
    refine ⟨p, named, ?_, post⟩
    intro x hx
    rw [pre] at hx
    cases at_ : (d.bank m).account p with
    | none => rw [at_] at hx; cases hx
    | some y =>
      rw [at_] at hx
      cases hx
      simp [SlotBank.get, at_]

/-- The very same interpreter supplies the selected execution in either
native branch of `written`. -/
theorem runs (r : Reading) (N : Native M) {s : L2State} {e : Exec (Evident M)}
    (clock : AtBankSlot d.bank s e) :
    NativeRuns r d.name d.decode d.bank (d.interpreter r N) s e := by
  intro m tx fee items used
  apply bank_native_runs N r d.key d.decode d.bank clock m tx fee items
  rcases used with ⟨ev, got⟩ | ⟨ev, got⟩
  · cases src : d.input m with
    | packet raw => exact .inl ⟨ev, by simpa only [interpreter, src, bankNative] using got⟩
    | ordered t => simp [interpreter, src] at got
  · cases src : d.input m with
    | packet raw => simp [interpreter, src] at got
    | ordered t => exact .inr ⟨ev, by simpa only [interpreter, src, bankNative] using got⟩

/-- Effects at the exact ledger step. For every write, both the ledger
pre-image and the new account come from one committed transaction. -/
def Writes (r : Reading) (N : Native M) (s : L2State) (e : Exec (Evident M)) (m : M) : Prop :=
  ∃ (tx : Dg) (fee slot : Word) (items : List EvItem) (t : Txn) (next : SlotBank) (o : ExecutedTxn),
    NativeUse (d.interpreter r N) e m tx fee items ∧ statementOf s e = stOf tx slot fee items ∧
    d.decode m = some (tx, t) ∧ (d.bank m).slot = s.slot ∧
    executeTxn (d.bank m).toBank t = .ok (.executed o none) ∧
    (d.bank m).commit t (.executed o none) = .ok next ∧
    e.fee = o.signatureFee + o.admitted.budget.priorityFee ∧
    ∀ k v, (k, v) ∈ e.writes →
      ∃ (i : Nat) (p : Pubkey), o.admitted.keys[i]? = some p ∧ o.admitted.writable[i]? = some true ∧
        d.name p = k ∧ get k s.accounts = ((d.bank m).account p).map r.account ∧ v = r.account (next.get p)

/-- Equality of the selected bank's slot suffices even when the other banks
visible to the interpreter are at different slots. -/
theorem at_bank_slot {s : L2State} {e : Exec (Evident M)} {m : M}
    (selected : e.evidence = .bytecode (.inl (.tx m)) ∨ e.evidence = .ordered (.inl (.tx m)))
    (clock : (d.bank m).slot = s.slot) : AtBankSlot d.bank s e := by
  intro m' which
  rcases selected with ev | ev <;> rcases which with which | which <;>
    rw [ev] at which <;> cases which <;> exact clock

theorem writes (r : Reading) (N : Native M) {s s' : L2State} {e : Exec (Evident M)}
    {cfg : Config} {H : Comp} {Q : Asked} {π : Permutation} {inst : Dg} {m : M}
    (selected : e.evidence = .bytecode (.inl (.tx m)) ∨ e.evidence = .ordered (.inl (.tx m)))
    (clock : (d.bank m).slot = s.slot) (nonempty : e.writes ≠ [])
    (step : PanZk.Zkvm.SolanaSquared.apply cfg (everything H Q π (d.interpreter r N) inst) s (.exec e) = some s') :
    d.Writes r N s e m := by
  have here := d.at_bank_slot selected clock
  rcases written (d.runs r N here) step nonempty with
    ⟨m', tx, fee, items, slot, use, st, _, t, next, o, dec, now, ran, committed, charged, each⟩ | ⟨_, closed, -⟩
  · have same : m = m' := by
      rcases use with ⟨which, -⟩ | ⟨which, -⟩ <;> rcases selected with ev | ev <;>
        rw [ev] at which <;> cases which <;> rfl
    subst m'
    have part : e.fee = fee.toNat := congrArg PanZk.Zkvm.SolanaSquared.SvmStatement.fee st
    refine ⟨tx, fee, slot, items, t, next, o, use, st, dec, now, ran, committed, part.trans charged, ?_⟩
    intro k v mem
    obtain ⟨i, rfl, hit⟩ := write_of st mem
    exact each _ _ _ hit
  · rcases selected with ev | ev <;> rw [ev] at closed <;> cases closed

/-- Changing the ledger fee while keeping the message cannot describe
another execution of this bank transaction. -/
#tooth tooth_native_fee : ∀ {r : Reading} {N : Native M} {s s' : L2State} {e e' : Exec (Evident M)} {m : M},
    d.Writes r N s e m → e.fee ≠ e'.fee → ¬ d.Writes r N s' e' m := by
  rintro r N s s' e e' m ⟨_, _, _, _, _, _, _, _, _, dec, _, ran, _, fee, -⟩ ne
    ⟨_, _, _, _, _, _, _, _, _, dec', _, ran', _, fee', -⟩
  rw [dec] at dec'
  cases dec'
  rw [ran] at ran'
  cases ran'
  exact ne (fee.trans fee'.symm)

variable {E ι : Type} [LawfulIntegralDomain E]

/-- Supply the native reader and its account naming to a deployment. -/
noncomputable def install (s : Setup E ι M) : Setup E ι M :=
  { s with reads := d.interpreter s.reading s.reads, name := d.name }

theorem install_carried (s : Setup E ι M) :
    RunsAsSolana (d.install s).reading (d.install s).name (d.install s).reads :=
  d.carried s.reading s.reads

end NativeSource

private theorem prefix_exec {cfg : Config} {be : Backend (Evident M)}
    {e : Exec (Evident M)} {after : List (Action (Evident M))} {s l : L2State} :
    ∀ (before : List (Action (Evident M))) {g : L2State},
      Run cfg be g (before ++ .exec e :: after) l → applyAll cfg be g before = some s →
      ∃ s', PanZk.Zkvm.SolanaSquared.apply cfg be s (.exec e) = some s'
  | [], _, run, first => by
    cases first
    cases run with
    | step went _ _ => exact ⟨_, went⟩
  | a :: before, _, run, first => by
    cases run with
    | step went _ more =>
      rw [applyAll, went] at first
      exact prefix_exec before more first

/-- A native write in the actual agreed run under a settled vault root,
at the slot of the ledger after exactly the indicated prefix. -/
theorem Safe.native_step {E ι : Type} [LawfulIntegralDomain E] [DecidableEq E]
    {setup : Setup E ι M} {d : NativeSource M} {p : Port} {g l s : L2State}
    {before after : List (Action (Evident M))} {e : Exec (Evident M)} {m : M}
    (safe : Safe (d.install setup) p g l (before ++ .exec e :: after))
    (prefix_ : applyAll (d.install setup).cfg (d.install setup).be g before = some s)
    (selected : e.evidence = .bytecode (.inl (.tx m)) ∨ e.evidence = .ordered (.inl (.tx m)))
    (clock : (d.bank m).slot = s.slot) (nonempty : e.writes ≠ []) :
    d.Writes setup.reading setup.reads s e m := by
  obtain ⟨s', step⟩ := prefix_exec before safe.ideal prefix_
  exact d.writes setup.reading setup.reads selected clock nonempty step

/-- From the actual life of a vault, recover one agreed history that
accounts for every nonempty native write. Each use of a message is
checked against its own pre-state, at the slot chosen by that history. -/
theorem NativeSource.safe_history {E ι : Type} [LawfulIntegralDomain E] [DecidableEq E]
    (d : NativeSource M) {setup : Setup E ι M}
    (a : Supposed (d.install setup)) (ok : ¬ Broke (d.install setup))
    (exists_ : SolanaLift.Vault.IsVault (setup.world setup.vault) setup.program) :
    ∃ p g l acts, Safe (d.install setup) p g l acts ∧
      ∀ before after (e : Exec (Evident M)) s m, acts = before ++ .exec e :: after →
        applyAll (d.install setup).cfg (d.install setup).be g before = some s →
        (e.evidence = .bytecode (.inl (.tx m)) ∨ e.evidence = .ordered (.inl (.tx m))) →
        (d.bank m).slot = s.slot → e.writes ≠ [] → d.Writes setup.reading setup.reads s e m := by
  obtain ⟨p, _, _, _, _, g, l, acts, _, _, safe, _⟩ := ((holds_of_life a).resolve_left ok) exists_
  refine ⟨p, g, l, acts, safe, ?_⟩
  rintro before after e s m rfl prefix_ chosen clock writes
  exact safe.native_step prefix_ chosen clock writes

#assert_std_axioms NativeSource.safe_history

#assert_std_axioms NativeSource.at_bank_slot NativeSource.packet_ok NativeSource.carried NativeSource.runs NativeSource.writes
  NativeSource.tooth_native_fee NativeSource.install_carried Safe.native_step

end SolanaLift.SolanaSquared.Whole
