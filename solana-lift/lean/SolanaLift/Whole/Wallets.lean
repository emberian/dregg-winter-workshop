-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Batch
import SolanaLift.WalletSigns
import Dsig.Tooth

/-!
# The transaction and authority behind a ledger debit

`Agreed.program` says that a run which wrote an account was shown. Where L1 ran the message itself (`Native.carries`), this file says what that has to be for the owner to have agreed (`RunsAsSolana`): the runtime's
own `executeTxn` and `commit`, of a packet whose signatures were checked, from a bank that has the ledger's accounts. For an on-curve wallet that loses lamports we recover its signature or the authority for a seeded address
(`a_debit_is_signed`, from `WalletSigns.debit_verified`).

`RunsAsSolana` is a premise: what L1's program for claims does is not proved to be that. And a message that an entry of the queue ordered (`Native.ordered`) comes without signatures; who posted the entry signed on
Solana, and that is not said here.
-/

namespace SolanaLift.SolanaSquared.Whole
open Svm PanZk.Zkvm SolanaLift.SolanaSquared SolanaLift.WalletSigns
open PanZk.Zkvm.SolanaSquared (Backend Config L2State Exec Key native get statementOf)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Dg Word Native Permutation EvItem stOf wide)

set_option autoImplicit false

variable {M : Type} {H : Comp} {Q : Asked} {π : Permutation} {cfg : Config} {N : Native M} {inst : Dg}

/-- **One transaction of Solana**, from the bank `b` to `next`: it came in a packet whose signatures the runtime checked, it was admitted, executed and committed. It does not name the native loader, whose the System
program is. -/
structure Transaction {raw : ByteArray} (v : Wire.VerifiedTxn raw) (b next : SlotBank) (a : Admitted) (o : TxnOutcome) : Prop where
  admitted : admitTxn b.toBank v.txn = .ok a
  ran : executeTxn b.toBank v.txn = .ok o
  success : o.error = none
  committed : b.commit v.txn o = .ok next
  loader : Pubkey.nativeLoader ∉ a.keys
  system : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader

/-- **A message that L1 carries out is a transaction of Solana**, on a bank that has the ledger's accounts, by the names `name`: each write is of an account of the bank, from what it was before the transaction to what
it was after. -/
def RunsAsSolana (r : Reading) (name : Pubkey → Key) (N : Native M) : Prop :=
  ∀ m tx fee items, N.carries m = some (tx, fee, items) → ∃ (raw : ByteArray) (v : Wire.VerifiedTxn raw) (b next : SlotBank) (a : Admitted) (o : TxnOutcome), Transaction v b next a o ∧
    ∀ k old new, EvItem.write k old new ∈ items → ∃ p, name p = wide k ∧ (∀ x, old = some x → x = r.account (b.get p)) ∧ new = r.account (next.get p)

/-- The write number `i` of a transaction is that of what its evidence says. -/
theorem write_of {P : Type} {s : L2State} {e : Exec P} {tx : Dg} {slot fee : Word} {items : List EvItem} (st : statementOf s e = stOf tx slot fee items) {k : Key} {u : PanZk.Zkvm.SolanaSquared.Account} (h : (k, u) ∈ e.writes) :
    ∃ d, k = wide d ∧ EvItem.write d (get k s.accounts) u ∈ items := by
  obtain ⟨i, hi, e1⟩ := List.getElem_of_mem h
  have after := congrArg PanZk.Zkvm.SolanaSquared.SvmStatement.after st
  have before := congrArg PanZk.Zkvm.SolanaSquared.SvmStatement.before st
  simp only [statementOf, stOf] at after before
  have a := congrArg (·[i]?) after
  have b := congrArg (·[i]?) before
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, e1, Option.map_some] at a b
  cases w : (items.filterMap EvItem.write?)[i]? with
  | none => rw [w] at a; cases a
  | some x =>
    rw [w] at a b
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at a b
    obtain ⟨y, my, ey⟩ := List.mem_filterMap.1 (List.mem_of_getElem? w)
    refine ⟨x.1, a.1, ?_⟩
    rw [b.2, a.2]
    cases y <;> simp only [EvItem.write?, reduceCtorEq, Option.some.injEq] at ey
    subst ey
    exact my

/-- What the ledger's lamports of a Solana account are. -/
theorem account_lamports {r : Reading} {a : Account} {l : Nat} {t : Option (PanZk.Zkvm.SolanaSquared.Asset × Nat)} {x : PanZk.Zkvm.SolanaSquared.Digest} (h : PanZk.Zkvm.SolanaSquared.Account.svm l t x = r.account a) : l = a.lamports := by
  unfold Reading.account at h
  split at h
  · cases h
  · cases h; rfl

/-- The same write in the action, the carried statement and the two banks
of a single verified packet. The name of a seeded wallet need not be the
key of a packet signer. Its base may have been authorized by a program.
The transaction-to-evidence relation here is the one in `RunsAsSolana`.
The abstract message type need not itself be a wire format. -/
def SignedFor (r : Reading) (name : Pubkey → Key) (N : Native M)
    (s : L2State) (e : Exec (Evident M)) (m : M) (k : Key) (l l' : Nat)
    (t t' : Option (PanZk.Zkvm.SolanaSquared.Asset × Nat)) (x x' : PanZk.Zkvm.SolanaSquared.Digest) : Prop :=
  ∃ (tx : Dg) (fee : Word) (items : List EvItem) (slot : Word) (d : Dg) (p : Pubkey) (raw : ByteArray) (v : Wire.VerifiedTxn raw)
      (b next : SlotBank) (a : Admitted) (o : TxnOutcome),
    e.evidence = .bytecode (.inl (.tx m)) ∧ N.carries m = some (tx, fee, items) ∧
    statementOf s e = stOf tx slot fee items ∧
    get k s.accounts = some (.svm l t x) ∧ (k, .svm l' t' x') ∈ e.writes ∧
    k = wide d ∧ EvItem.write d (some (.svm l t x)) (.svm l' t' x') ∈ items ∧
    name p = k ∧ Transaction v b next a o ∧
    (∀ i old new, EvItem.write i old new ∈ items → ∃ q, name q = wide i ∧
      (∀ z, old = some z → z = r.account (b.get q)) ∧ new = r.account (next.get q)) ∧
    PanZk.Zkvm.SolanaSquared.Account.svm l t x = r.account (b.get p) ∧
    PanZk.Zkvm.SolanaSquared.Account.svm l' t' x' = r.account (next.get p) ∧
    l = (b.get p).lamports ∧ l' = (next.get p).lamports ∧ (next.get p).lamports < (b.get p).lamports ∧
    (Wallet (b.get p) → Crypto.Ed25519.isOnCurve p.bytes = true →
      (∃ (i : Nat) (sig : ByteArray), v.signatures[i]? = some sig ∧ v.txn.staticKeys[i]? = some p ∧
        Wire.verifySignature v.message sig p.bytes = true) ∨ BaseSigned v.txn a.keys (record b v.txn a o) p)

/-- A different old balance cannot be substituted into the same ledger entry. -/
#tooth tooth_debit_old_balance : ∀ {r : Reading} {name : Pubkey → Key} {s : L2State} {e m k l l' t t' x x' n},
    get k s.accounts = some (.svm n t x) → n ≠ l → ¬ SignedFor r name N s e m k l l' t t' x x' := by
  rintro r name s e m k l l' t t' x x' n at_ ne
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, old, _⟩
  cases at_.symm.trans old
  exact ne rfl

/-- Recover the verified transaction behind this particular carried debit. -/
theorem a_debit_is_signed {r : Reading} {name : Pubkey → Key} (runs : RunsAsSolana r name N) {s s' : L2State} {e : Exec (Evident M)} {m : M} (ev : e.evidence = .bytecode (.inl (.tx m)))
    (h : PanZk.Zkvm.SolanaSquared.apply cfg (everything H Q π N inst) s (.exec e) = some s') {k : Key} {l l' : Nat} {t t' : Option (PanZk.Zkvm.SolanaSquared.Asset × Nat)} {x x' : PanZk.Zkvm.SolanaSquared.Digest}
    (had : get k s.accounts = some (.svm l t x)) (wrote : (k, .svm l' t' x') ∈ e.writes) (less : l' < l) : SignedFor r name N s e m k l l' t t' x x' := by
  classical
  have some_ : e.writes ≠ [] := fun z => by rw [z] at wrote; cases wrote
  have acc := (PanZk.Zkvm.SolanaSquared.clear_some (PanZk.Zkvm.SolanaSquared.exec_clears h).2).2.1.resolve_left some_
  rw [ev] at acc
  obtain ⟨tx, fee, items, slot, carried, st⟩ := of_decide_eq_true acc
  obtain ⟨raw, v, b, next, a, o, T, each⟩ := runs m tx fee items carried
  obtain ⟨d, rfl, w⟩ := write_of st wrote
  obtain ⟨p, named, old, new⟩ := each _ _ _ w
  have l0 := account_lamports (old _ had)
  have l1 := account_lamports new
  rw [had] at w
  have debit : (next.get p).lamports < (b.get p).lamports := by omega
  exact ⟨tx, fee, items, slot, d, p, raw, v, b, next, a, o, ev, carried, st, had, wrote, rfl, w,
    named, T, each, old _ had, new, l0, l1, debit, fun wallet point =>
      debit_verified v T.admitted T.ran T.committed T.loader T.system wallet point debit⟩

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.write_of SolanaLift.SolanaSquared.Whole.tooth_debit_old_balance SolanaLift.SolanaSquared.Whole.a_debit_is_signed
