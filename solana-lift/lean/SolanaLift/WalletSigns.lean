-- SPDX-License-Identifier: AGPL-3.0-or-later
import Svm.Proof.Foreign
import Svm.Proof.Privilege
import Dsig.Tactics.StdAxioms

/-!
# A wallet's lamports fall only when it signed

A wallet is an account that the system program owns and that has no data. The theorems are about any transaction that the
runtime specification `Svm` executes and commits, whatever programs it runs and however they invoke each other.

* `wallet_kept`: when nobody in the transaction can sign for a wallet, it stays a wallet, with no fewer lamports.
* `debit_signed`, `taken_signed`: so a wallet that lost lamports, or got another owner or data, was signed for. There are
  three ways, and the runtime has no other: its key signed the transaction (`Signer`; the fee payer's is one of these); a
  program derives the address from seeds and signs for it when it invokes (`DerivedFrom`); or the address is made of a base
  key, a seed and an owner, and the system program takes the base key's signature for it (`SeededFrom`).
* `debit_signer`: for an address of neither of the last two kinds, the transaction has its signature.
* `debit_verified`: for a key pair's wallet and a transaction that came in a packet, that is a signature which the runtime
  verified under the wallet's key. The second way is closed there, for no program derives a point of the curve.

`Svm.SlotBank.commit_changed` says who owned an account that lost lamports. Every wallet has the same owner, so what
protects one is in the system program's own code: each of its instructions asks for a signature before it takes lamports
from an account or gives it space or an owner (`system_ret`). Other programs own no wallet (`held_ctx`), and an invoked
instruction has only the signers that its caller has or derives (`prepared_legit`).
-/

namespace SolanaLift.WalletSigns
open Svm

/-! ## Runs that keep a property and say something of what they return -/

/-- `m` keeps `I`, and what it returns has the property `Q`. -/
structure Ret {σ ε α : Type} (I : σ → Prop) (m : ExceptT ε (StateM σ) α) (Q : α → Prop) : Prop where
  out : ∀ s, I s → I (m.run.run s).2 ∧ ∀ a, (m.run.run s).1 = .ok a → Q a

namespace Ret
variable {σ ε α β : Type} {I : σ → Prop}

theorem inv {m : ExceptT ε (StateM σ) α} {Q : α → Prop} (h : Ret I m Q) : Inv I m := ⟨fun s hs => (h.out s hs).1⟩

theorem of_inv {m : ExceptT ε (StateM σ) α} (h : Inv I m) : Ret I m (fun _ => True) :=
  ⟨fun s hs => ⟨h.keep s hs, fun _ _ => trivial⟩⟩

theorem pure {a : α} {Q : α → Prop} (h : Q a) : Ret I (Pure.pure a : ExceptT ε (StateM σ) α) Q :=
  ⟨fun _ hs => ⟨hs, fun _ e => by cases e; exact h⟩⟩

theorem throw {e : ε} {Q : α → Prop} : Ret I (MonadExcept.throw e : ExceptT ε (StateM σ) α) Q :=
  ⟨fun _ hs => ⟨hs, fun _ e => by cases e⟩⟩

theorem bind {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β} {Q : α → Prop} {R : β → Prop}
    (hm : Ret I m Q) (hf : ∀ a, Q a → Ret I (f a) R) : Ret I (m >>= f) R := by
  refine ⟨fun s hs => ?_⟩
  have h := hm.out s hs
  rw [Wp.run_bind]
  rcases hr : m.run.run s with ⟨r, s'⟩
  rw [hr] at h
  cases r with
  | ok a => exact (hf a (h.2 a rfl)).out s' h.1
  | error e => exact ⟨h.1, fun _ e => by cases e⟩

theorem bind_inv {m : ExceptT ε (StateM σ) α} {f : α → ExceptT ε (StateM σ) β} {Q : α → Prop}
    (hm : Ret I m Q) (hf : ∀ a, Q a → Inv I (f a)) : Inv I (m >>= f) :=
  (bind hm fun a h => of_inv (hf a h)).inv

theorem throw_bind {e : ε} {f : α → ExceptT ε (StateM σ) β} {R : β → Prop} :
    Ret I ((MonadExcept.throw e : ExceptT ε (StateM σ) α) >>= f) R :=
  bind (Q := fun _ => False) throw fun _ h => h.elim

theorem bind_get {f : σ → ExceptT ε (StateM σ) β} {R : β → Prop} (h : ∀ s, I s → Ret I (f s) R) :
    Ret I ((MonadState.get : ExceptT ε (StateM σ) σ) >>= f) R :=
  ⟨fun s hs => (h s hs).out s hs⟩

theorem ite {c : Prop} [Decidable c] {a b : ExceptT ε (StateM σ) α} {Q : α → Prop}
    (ha : c → Ret I a Q) (hb : ¬c → Ret I b Q) : Ret I (if c then a else b) Q := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

/-- The value a loop's step hands on has the property `J`. -/
def Step (J : β → Prop) : ForInStep β → Prop
  | .done b => J b
  | .yield b => J b

theorem forIn_array {γ : Type} {J : β → Prop} (xs : Array γ) (init : β)
    (f : γ → β → ExceptT ε (StateM σ) (ForInStep β)) (h0 : J init)
    (hf : ∀ x b, J b → Ret I (f x b) (Step J)) : Ret I (forIn xs init f) J := by
  rw [← Array.forIn_toList]
  generalize xs.toList = l
  induction l generalizing init with
  | nil => exact pure h0
  | cons x rest ih =>
    rw [List.forIn_cons]
    refine bind (hf x init h0) fun r hr => ?_
    cases r with
    | done b => exact pure hr
    | yield b => exact ih b hr

end Ret

/-! ## Who may have signed -/

variable {K : Array Pubkey} {S : Pubkey → Prop} {W : StoreRule} {P : TxnCtx → Prop}

/-- Every account that the instruction marks as a signer has a key that may sign. -/
def Legit (K : Array Pubkey) (S : Pubkey → Prop) (instr : InstrInfo) : Prop :=
  ∀ ia ∈ instr.accounts, ia.isSigner = true → ∀ x, K[ia.indexInTxn]? = some x → S x

/-- The addresses that a program among the keys derives may sign. -/
def Derives (K : Array Pubkey) (S : Pubkey → Prop) : Prop :=
  ∀ program ∈ K, ∀ seeds bump (x : Pubkey), derivePda program.bytes seeds bump = some x.bytes → S x

/-- An invoker that keeps `P` when it is given an instruction whose signers may sign. -/
def KeepsLegit (K : Array Pubkey) (S : Pubkey → Prop) (P : TxnCtx → Prop) (invoke : Invoker) : Prop :=
  ∀ t instr cu, Legit K S instr → P t → P (invoke t instr cu).txn

/-- An invoked instruction has no signer but its caller's and the addresses that the caller derives. -/
theorem prepared_legit {t : TxnCtx} {caller callee : InstrInfo} {ci : CpiInstr} {signers : Array ByteArray}
    (keys : t.keys = K) (legit : Legit K S caller) (derived : ∀ b ∈ signers, ∀ x : Pubkey, b = x.bytes → S x)
    (h : prepareInstruction t caller ci signers = .ok callee) : Legit K S callee := by
  intro a ha signs x hx
  obtain ⟨found, _, signer⟩ := prepareInstruction_no_escalation h a (by simpa using ha)
  rcases signer signs with hs | hs
  · obtain ⟨lt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    refine legit _ (Array.getElem_mem lt) (by simpa [TxnCtx.isSignerIdx, lt] using hs) x ?_
    rw [show caller.accounts[a.indexInCaller].indexInTxn = a.indexInTxn by simpa using hp]
    exact hx
  · rw [keys, hx] at hs
    exact derived _ (by simpa using hs) x (by simp)

/-! ## The system program -/

section
open Svm.System

/-- The account at `i` is the wallet `w`, with no fewer lamports. -/
def Whole (i : Nat) (w : Account) (t : TxnCtx) : Prop :=
  ∃ l, w.lamports ≤ l ∧ t.accounts[i]? = some { w with lamports := l }

/-- What the system program keeps while it runs `i0`. -/
def Own (K : Array Pubkey) (i : Nat) (w : Account) (i0 : InstrInfo) (s : TxnCtx × InstrInfo) : Prop :=
  s.1.keys = K ∧ s.2 = i0 ∧ Whole i w s.1

/-- The instruction's account `j` is not the transaction's account `i`. -/
def Off (i0 : InstrInfo) (i j : Nat) : Prop := ∀ ia, i0.accounts[j]? = some ia → ia.indexInTxn ≠ i

theorem Whole.set_ne {i idx : Nat} {w a : Account} {t : TxnCtx} (h : Whole i w t) (ne : idx ≠ i) :
    Whole i w (t.setAccount idx a) := by
  obtain ⟨l, hl, ha⟩ := h
  exact ⟨l, hl, by rw [TxnCtx.setAccount_get_ne t a (Ne.symm ne)]; exact ha⟩

theorem instrAcct_at {t : TxnCtx} {instr : InstrInfo} {j idx : Nat} {a : Account}
    (h : t.instrAcct? instr j = some (idx, a)) :
    ∃ ia, instr.accounts[j]? = some ia ∧ ia.indexInTxn = idx ∧ t.accounts[idx]? = some a := by
  obtain ⟨ia, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x, h3, h4⟩ := Option.map_eq_some_iff.mp h2
  cases h4
  exact ⟨ia, h1, rfl, h3⟩

variable {i : Nat} {w : Account} {i0 : InstrInfo} {k : Pubkey}

theorem lift_ret {f : TxnCtx → InstrInfo → Except InstrError TxnCtx}
    (h : ∀ t t', t.keys = K → Whole i w t → f t i0 = .ok t' → t'.keys = K ∧ Whole i w t') :
    Ret (Own K i w i0) (lift f) (fun _ => True) := by
  refine ⟨fun s hs => ⟨?_, fun _ _ => trivial⟩⟩
  obtain ⟨t, ins⟩ := s
  obtain ⟨hk, hi, hw⟩ := hs
  change ins = i0 at hi
  subst hi
  change Own K i w ins ((match f t ins with | .ok t => setTxn t | .error e => throw e : System.M Unit).run.run (t, ins)).2
  cases e : f t ins with
  | error _ => exact ⟨hk, rfl, hw⟩
  | ok t' => obtain ⟨a, b⟩ := h t t' hk hw e; exact ⟨a, rfl, b⟩

/-- An operation on one account that is not the wallet's. -/
theorem frame_keeps {t t' : TxnCtx} {idx : Nat} (hw : Whole i w t) (ne : idx ≠ i) (fr : TxnCtx.Frame t t' idx) :
    Whole i w t' := by
  obtain ⟨l, hl, ha⟩ := hw
  exact ⟨l, hl, by rw [fr.2 i (Ne.symm ne)]; exact ha⟩

theorem setLamports_keys {t t' : TxnCtx} {instr : InstrInfo} {j l : Nat} (h : t.setLamports instr j l = .ok t') :
    t'.keys = t.keys := by
  obtain ⟨idx, a, ha, _⟩ := TxnCtx.setLamports_frame h
  rw [(TxnCtx.setLamports_ok ha h).2.2]
  split <;> rfl

theorem setOwner_keys {t t' : TxnCtx} {instr : InstrInfo} {j : Nat} {o : Pubkey} (h : t.setOwner instr j o = .ok t') :
    t'.keys = t.keys := by
  unfold TxnCtx.setOwner at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem setDataLength_keys {t t' : TxnCtx} {instr : InstrInfo} {j n : Nat} (h : t.setDataLength instr j n = .ok t') :
    t'.keys = t.keys := by
  unfold TxnCtx.setDataLength at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem setOwner_ret {j : Nat} (off : Off i0 i j) (o : Pubkey) :
    Ret (Own K i w i0) (lift fun t ins => t.setOwner ins j o) (fun _ => True) :=
  lift_ret fun t t' hk hw h => by
    obtain ⟨idx, a, ha, fr⟩ := TxnCtx.setOwner_frame h
    obtain ⟨ia, h1, h2, _⟩ := instrAcct_at ha
    exact ⟨(setOwner_keys h).trans hk, frame_keeps hw (h2 ▸ off ia h1) fr⟩

theorem setDataLength_ret {j : Nat} (off : Off i0 i j) (n : Nat) :
    Ret (Own K i w i0) (lift fun t ins => t.setDataLength ins j n) (fun _ => True) :=
  lift_ret fun t t' hk hw h => by
    obtain ⟨⟨idx, a, ha, fr⟩, _⟩ := TxnCtx.setDataLength_ok h
    obtain ⟨ia, h1, h2, _⟩ := instrAcct_at ha
    exact ⟨(setDataLength_keys h).trans hk, frame_keeps hw (h2 ▸ off ia h1) fr⟩

theorem setNonceState_ret {j : Nat} (off : Off i0 i j) (st : NonceState) :
    Ret (Own K i w i0) (setNonceState j st) (fun _ => True) :=
  lift_ret fun t t' hk hw h => by
    obtain ⟨idx, a, ha, _, _, rfl⟩ := TxnCtx.writeDataAt_ok h
    obtain ⟨ia, h1, h2, _⟩ := instrAcct_at ha
    exact ⟨hk, hw.set_ne (h2 ▸ off ia h1)⟩

theorem setLamports_ret {j : Nat} (off : Off i0 i j) (l : Nat) :
    Ret (Own K i w i0) (System.setLamports j l) (fun _ => True) :=
  lift_ret fun t t' hk hw h => by
    obtain ⟨idx, a, ha, fr⟩ := TxnCtx.setLamports_frame h
    obtain ⟨ia, h1, h2, _⟩ := instrAcct_at ha
    exact ⟨(setLamports_keys h).trans hk, frame_keeps hw (h2 ▸ off ia h1) fr⟩

/-- A step that leaves the state alone, and what it returns in a state with `Own`. -/
theorem reads_ret {σ ε α : Type} {I : σ → Prop} {m : ExceptT ε (StateM σ) α} {g : σ → Except ε α} {Q : α → Prop}
    (hr : Reads m g) (h : ∀ s a, I s → g s = .ok a → Q a) : Ret I m Q :=
  ⟨fun s hs => by rw [hr s]; exact ⟨hs, fun a e => h s a hs e⟩⟩

theorem ro_ret {σ ε α : Type} {I : σ → Prop} {m : ExceptT ε (StateM σ) α} (hr : ReadOnly m) :
    Ret I m (fun _ => True) := ⟨fun s hs => ⟨by rw [hr.run s]; exact hs, fun _ _ => trivial⟩⟩

theorem keyAt_ret (j : Nat) : Ret (Own K i w i0) (System.keyAt j)
    (fun x => ∃ ia, i0.accounts[j]? = some ia ∧ K[ia.indexInTxn]? = some x) := by
  refine reads_ret (g := fun s => match s.2.accounts[j]? with
    | none => .error .missingAccount
    | some ia => match s.1.keys[ia.indexInTxn]? with
      | none => .error .missingAccount
      | some x => .ok x) ?_ ?_
  · intro s
    change ((match s.2.accounts[j]? with
      | some ia => (txn >>= fun t => match t.keys[ia.indexInTxn]? with
        | some x => pure x
        | _ => throw .missingAccount : System.M Pubkey)
      | _ => throw .missingAccount) : System.M Pubkey).run.run s = _
    dsimp only
    cases s.2.accounts[j]? with
    | none => rfl
    | some ia =>
      change ((match s.1.keys[ia.indexInTxn]? with
        | some x => (pure x : System.M Pubkey)
        | _ => throw .missingAccount) : System.M Pubkey).run.run s = _
      dsimp only
      cases s.1.keys[ia.indexInTxn]? <;> rfl
  · intro s x ⟨hk, hi, _⟩ h
    rw [hi, hk] at h
    split at h
    · cases h
    · rename_i ia hia
      split at h
      · cases h
      · cases h; exact ⟨ia, hia, ‹_›⟩

theorem isSigner_ret (j : Nat) : Ret (Own K i w i0) (System.isSigner j)
    (fun r => r = true → ∃ ia, i0.accounts[j]? = some ia ∧ ia.isSigner = true) := by
  refine reads_ret (g := fun s => match s.2.accounts[j]? with
    | none => .error .missingAccount | some ia => .ok ia.isSigner) ?_ ?_
  · intro s
    change ((match s.2.accounts[j]? with
      | some ia => (pure ia.isSigner : System.M Bool) | _ => throw .missingAccount) : System.M Bool).run.run s = _
    dsimp only
    cases s.2.accounts[j]? <;> rfl
  · intro s x ⟨_, hi, _⟩ h yes
    rw [hi] at h
    split at h
    · cases h
    · cases h; exact ⟨_, ‹_›, yes⟩

theorem anySigned_ret (legit : Legit K S i0) (x : Pubkey) :
    Ret (Own K i w i0) (System.anySigned x) (fun r => r = true → S x) := by
  refine reads_ret (g := fun s => .ok (s.2.accounts.any fun ia => ia.isSigner && s.1.keys[ia.indexInTxn]? == some x))
    (fun _ => rfl) ?_
  intro s r ⟨hk, hi, _⟩ h yes
  cases h
  rw [hi, hk] at yes
  obtain ⟨j, lt, hj⟩ := Array.any_eq_true.mp yes
  simp only [Bool.and_eq_true, beq_iff_eq] at hj
  exact legit _ (Array.getElem_mem lt) hj.1 x hj.2

theorem checkedAdd_ret (j amt : Nat) : Ret (Own K i w i0) (checkedAdd j amt) (fun _ => True) := by
  refine ⟨fun s hs => ⟨?_, fun _ _ => trivial⟩⟩
  have key : InvAt (Own K i w i0) s (checkedAdd j amt) := by
    unfold checkedAdd
    refine acctAt_bind_at j fun idx a ha => ?_
    split
    · exact InvAt.throw_bind
    · refine InvAt.assume fun hs => ?_
      obtain ⟨t, ins⟩ := s
      obtain ⟨hk, hi, hw⟩ := hs
      change ins = i0 at hi
      subst hi
      refine ⟨fun _ => ?_⟩
      change Own K i w ins ((match t.setLamports ins j (a.lamports + amt) with
        | .ok t => setTxn t | .error e => throw e : System.M Unit).run.run (t, ins)).2
      cases e : t.setLamports ins j (a.lamports + amt) with
      | error _ => exact ⟨hk, rfl, hw⟩
      | ok t' =>
        refine ⟨(setLamports_keys e).trans hk, rfl, ?_⟩
        change Whole i w t'
        rw [(TxnCtx.setLamports_ok ha e).2.2]
        split
        · exact hw
        · by_cases ne : idx = i
          · subst ne
            obtain ⟨l, hl, hacc⟩ := hw
            obtain ⟨_, _, _, hacc'⟩ := instrAcct_at ha
            have := (Array.getElem?_eq_some_iff.mp hacc).choose
            rw [hacc] at hacc'
            cases hacc'
            exact ⟨l + amt, Nat.le_trans hl (Nat.le_add_right _ _), by
              simp [TxnCtx.setAccount, Array.set!_eq_setIfInBounds, this]⟩
          · exact hw.set_ne ne
  exact key.keep hs

theorem decodeNonce_ret (small : w.data.size = 0) (j : Nat) :
    Ret (Own K i w i0) (decodeNonce j) (fun _ => Off i0 i j) := by
  refine ⟨fun s hs => ⟨by rw [(decodeNonce_ro j).run s]; exact hs, fun st e ia hia here => ?_⟩⟩
  obtain ⟨hk, hi, l, _, hacc⟩ := hs
  have at' : s.1.instrAcct? s.2 j = some (i, { w with lamports := l }) := by
    simp [TxnCtx.instrAcct?, hi, hia, here, hacc]
  have none : NonceState.decode w.data = none := by
    have : w.data = ByteArray.empty := ByteArray.size_eq_zero_iff.mp small
    rw [this]; rfl
  unfold decodeNonce at e
  rw [Wp.run_bind, acctAt_reads j s] at e
  simp only [acctResult, at'] at e
  change ((match NonceState.decode w.data with
    | some s => (pure s : System.M NonceState) | _ => throw InstrError.invalidAccountData).run.run s).1 = _ at e
  rw [none] at e
  cases e
end

/-- A wallet at `i` with the key `k`, which has not signed: neither under its key nor through a base key that it is an address of. -/
structure Unsigned (K : Array Pubkey) (S : Pubkey → Prop) (i : Nat) (k : Pubkey) (w : Account) : Prop where
  key : K[i]? = some k
  own : ¬S k
  seeded : ∀ base seed owner, S base → System.addressWithSeed base seed owner ≠ .ok k
  small : w.data.size = 0
  owner : w.owner = Pubkey.systemProgram

section
open Svm.System
variable {i : Nat} {w : Account} {i0 : InstrInfo} {k : Pubkey}

theorem off_key (u : Unsigned K S i k w) {j : Nat} {x : Pubkey}
    (h : ∃ ia, i0.accounts[j]? = some ia ∧ K[ia.indexInTxn]? = some x) (ne : x ≠ k) : Off i0 i j := by
  obtain ⟨ia, h1, h2⟩ := h
  intro ia' h1' here
  rw [h1] at h1'
  cases h1'
  rw [here, u.key] at h2
  cases h2
  exact ne rfl

theorem off_signer (u : Unsigned K S i k w) (legit : Legit K S i0) {j : Nat}
    (h : ∃ ia, i0.accounts[j]? = some ia ∧ ia.isSigner = true) : Off i0 i j := by
  obtain ⟨ia, h1, h2⟩ := h
  intro ia' h1' here
  rw [h1] at h1'
  cases h1'
  exact u.own (legit ia (Array.mem_of_getElem? h1) h2 k (here ▸ u.key))

theorem step {α β : Type} {I : TxnCtx × InstrInfo → Prop} {m : System.M α} {f : α → System.M β} {Q : β → Prop}
    (hr : ReadOnly m) (h : ∀ a, Ret I (f a) Q) : Ret I (m >>= f) Q := (ro_ret hr).bind fun a _ => h a

/-- `Ret` goals of the system program, by the shape of the program. -/
local macro "sys" "[" ts:term,* "]" : tactic => do
  let user ← ts.getElems.mapM fun t => `(tactic| (with_reducible refine $t))
  `(tactic| repeat' first
    | exact Ret.throw
    | exact Ret.pure trivial
    | (with_reducible refine Ret.bind (Ret.throw (Q := fun _ => False)) ?_; exact fun _ h => h.elim)
    | (with_reducible refine Ret.bind (Ret.pure (Q := fun _ => True) trivial) fun _ _ => ?_)
    $[| $user:tactic]*
    | (with_reducible refine step (by inv_leaf) fun _ => ?_)
    | (with_reducible refine step (by intro _; inv_leaf) fun _ => ?_)
    | split
    | dsimp only)

variable (u : Unsigned K S i k w) (legit : Legit K S i0)

theorem checkedSub_ret {j : Nat} (off : Off i0 i j) (amt : Nat) :
    Ret (Own K i w i0) (checkedSub j amt) (fun _ => True) := by
  unfold checkedSub
  sys [setLamports_ret off _]

theorem transferVerified_ret (amount : Nat) {src : Nat} (dst : Nat) (off : Off i0 i src) :
    Ret (Own K i w i0) (transferVerified amount src dst) (fun _ => True) := by
  unfold transferVerified
  sys [(checkedSub_ret off _).bind fun _ _ => checkedAdd_ret _ _]

include u legit

theorem transfer_ret (amount src dst : Nat) :
    Ret (Own K i w i0) (System.transfer amount src dst) (fun _ => True) := by
  unfold System.transfer
  refine (isSigner_ret src).bind fun r hr => ?_
  dsimp only
  split
  · sys []
  · rename_i yes
    exact transferVerified_ret _ _ (off_signer u legit (hr (by simpa using yes)))

omit u in
theorem allocate_ret (j space : Nat) (authority : Pubkey) (ha : S authority → Off i0 i j) :
    Ret (Own K i w i0) (allocate j space authority) (fun _ => True) := by
  unfold allocate
  refine (anySigned_ret legit authority).bind fun r hr => ?_
  dsimp only
  split
  · sys []
  · rename_i yes
    have off := ha (hr (by simpa using yes))
    sys [setDataLength_ret off _]

omit u in
theorem assign_ret (j : Nat) (owner authority : Pubkey) (ha : S authority → Off i0 i j) :
    Ret (Own K i w i0) (assign j owner authority) (fun _ => True) := by
  unfold assign
  refine step (acctAt_ro _) fun a => ?_
  split
  · exact Ret.pure trivial
  · refine (anySigned_ret legit authority).bind fun r hr => ?_
    split
    · sys []
    · rename_i yes
      exact setOwner_ret (ha (hr (by simpa using yes))) _

omit u in
theorem allocateAndAssign_ret (j space : Nat) (owner authority : Pubkey) (ha : S authority → Off i0 i j) :
    Ret (Own K i w i0) (allocateAndAssign j space owner authority) (fun _ => True) :=
  (allocate_ret legit j space authority ha).bind fun _ _ => assign_ret legit j owner authority ha

theorem createAccount_ret (src dst lamports space : Nat) (owner authority : Pubkey) (ha : S authority → Off i0 i dst) :
    Ret (Own K i w i0) (createAccount src dst lamports space owner authority) (fun _ => True) := by
  unfold createAccount
  sys [(allocateAndAssign_ret legit dst space owner authority ha).bind fun _ _ => transfer_ret u legit lamports src dst]

omit legit

theorem advanceNonce_ret (env : Env) : Ret (Own K i w i0) (advanceNonce env) (fun _ => True) := by
  unfold advanceNonce
  sys [(decodeNonce_ret u.small _).bind fun _ off => ?_, setNonceState_ret ‹_› _]

theorem initializeNonce_ret (env : Env) (authority : Pubkey) :
    Ret (Own K i w i0) (initializeNonce env authority) (fun _ => True) := by
  unfold initializeNonce
  sys [(decodeNonce_ret u.small _).bind fun _ off => ?_, setNonceState_ret ‹_› _]

theorem authorizeNonce_ret (authority : Pubkey) :
    Ret (Own K i w i0) (authorizeNonce authority) (fun _ => True) := by
  unfold authorizeNonce
  sys [(decodeNonce_ret u.small _).bind fun _ off => ?_, setNonceState_ret ‹_› _]

theorem upgradeNonce_ret : Ret (Own K i w i0) upgradeNonce (fun _ => True) := by
  unfold upgradeNonce
  sys [(decodeNonce_ret u.small _).bind fun _ off => ?_, setNonceState_ret ‹_› _]

theorem withdrawNonce_ret (env : Env) (amount : Nat) :
    Ret (Own K i w i0) (withdrawNonce env amount) (fun _ => True) := by
  unfold withdrawNonce
  sys [(decodeNonce_ret u.small _).bind fun _ off => ?_, (setNonceState_ret ‹_› _).bind fun _ _ => ?_,
    (checkedSub_ret ‹_› _).bind fun _ _ => checkedAdd_ret _ _]

/-- An address made of a base key and a seed is not the wallet's when the base key has signed. -/
theorem verifySeedAddress_ret (expected base : Pubkey) (seed : ByteArray) (owner : Pubkey) :
    Ret (Own K i w i0) (verifySeedAddress expected base seed owner) (fun _ => S base → expected ≠ k) := by
  refine ⟨fun s hs => ⟨by rw [(verifySeedAddress_ro expected base seed owner).run s]; exact hs, fun _ e sb same => ?_⟩⟩
  unfold verifySeedAddress createWithSeed at e
  cases h : addressWithSeed base seed owner with
  | error _ => rw [h] at e; cases e
  | ok x =>
    rw [h] at e
    by_cases hx : x = expected
    · exact u.seeded base seed owner sb (by rw [h, hx, same])
    · have : ((if x ≠ expected then custom errAddressWithSeedMismatch else pure () : System.M Unit).run.run s).1 = _ := e
      rw [ite_eq_left hx] at this
      cases this

theorem createWithSeed_ret (base : Pubkey) (seed : ByteArray) (owner : Pubkey) :
    Ret (Own K i w i0) (createWithSeed base seed owner) (fun x => S base → x ≠ k) := by
  unfold createWithSeed
  split
  · exact Ret.pure fun sb same => u.seeded base seed owner sb (by rw [← same]; assumption)
  · exact Ret.throw

include legit

/-- **The system program takes nothing from a wallet that has not signed**, and changes neither its owner nor its data. -/
theorem system_ret (env : Env) (data : ByteArray) : Ret (Own K i w i0) (System.execute env data) (fun _ => True) := by
  have own (x : Pubkey) (j : Nat) (h : ∃ ia, i0.accounts[j]? = some ia ∧ K[ia.indexInTxn]? = some x) :
      S x → Off i0 i j := fun sx => off_key u h fun e => u.own (e ▸ sx)
  unfold System.execute
  split
  · split
    · refine step (requireAccts_ro _) fun _ => (keyAt_ret 1).bind fun x hx => ?_
      exact createAccount_ret u legit _ _ _ _ _ _ (own x 1 hx)
    · sys [(keyAt_ret 0).bind fun x hx => ?_, transfer_ret u legit _ _ _,
        (allocateAndAssign_ret legit _ _ _ _ (own _ 0 (by assumption))).bind fun _ _ => ?_]
    · refine step (requireAccts_ro _) fun _ => step (acctAt_ro _) fun _ => (keyAt_ret 0).bind fun x hx => ?_
      exact assign_ret legit _ _ _ (own x 0 hx)
    · exact step (requireAccts_ro _) fun _ => transfer_ret u legit _ _ _
    · refine step (requireAccts_ro _) fun _ => (keyAt_ret 1).bind fun x hx => ?_
      refine (verifySeedAddress_ret u x _ _ _).bind fun _ ne => ?_
      exact createAccount_ret u legit _ _ _ _ _ _ fun sb => off_key u hx (ne sb)
    · exact advanceNonce_ret u env
    · exact withdrawNonce_ret u env _
    · exact initializeNonce_ret u env _
    · exact authorizeNonce_ret u _
    · refine step (requireAccts_ro _) fun _ => step (acctAt_ro _) fun _ => (keyAt_ret 0).bind fun x hx => ?_
      exact allocate_ret legit _ _ _ (own x 0 hx)
    · refine step (requireAccts_ro _) fun _ => step (acctAt_ro _) fun _ => (keyAt_ret 0).bind fun x hx => ?_
      refine (verifySeedAddress_ret u x _ _ _).bind fun _ ne => ?_
      exact allocateAndAssign_ret legit _ _ _ _ fun sb => off_key u hx (ne sb)
    · refine step (requireAccts_ro _) fun _ => step (acctAt_ro _) fun _ => (keyAt_ret 0).bind fun x hx => ?_
      refine (verifySeedAddress_ret u x _ _ _).bind fun _ ne => ?_
      exact assign_ret legit _ _ _ fun sb => off_key u hx (ne sb)
    · refine step (requireAccts_ro _) fun _ => (isSigner_ret 1).bind fun r hr => ?_
      split
      · sys []
      · rename_i yes
        refine (keyAt_ret 1).bind fun base hb => ?_
        have sb : S base := by
          obtain ⟨ia, h1, h2⟩ := hb
          obtain ⟨ia', h1', yes'⟩ := hr (by simpa using yes)
          rw [h1] at h1'
          cases h1'
          exact legit ia (Array.mem_of_getElem? h1) yes' base h2
        refine (createWithSeed_ret u base _ _).bind fun x ne => (keyAt_ret 0).bind fun y hy => ?_
        by_cases same : x = y
        · subst same
          sys [transferVerified_ret _ _ (off_key u hy (ne sb))]
        · rw [ite_eq_left same]
          exact Ret.bind (Q := fun _ => False)
            (reads_ret (custom_reads _) fun _ _ _ e => by cases e) fun _ h => h.elim
    · exact upgradeNonce_ret u
  · exact Ret.throw

end

/-! ## The invoke syscalls -/

namespace Calls
open Svm.Sys
variable {r : Array RegionDesc} {i0 : InstrInfo}

theorem translateSigners_ret (hP : CtxInv W P) (derives : Derives K S) {program : Pubkey} (mem : program ∈ K)
    (va cnt : Nat) : Ret (SyscallInv P r i0) (translateSigners va cnt program)
      (fun signers => ∀ b ∈ signers, ∀ x : Pubkey, b = x.bytes → S x) := by
  have descs (v c m) : Inv (SyscallInv P r i0) (readSliceDescs v c m) :=
    Inv.and (readSliceDescs_inv hP v c m) (readSliceDescs_regs r i0 v c m)
  have bytes (d) : Inv (SyscallInv P r i0) (readDescBytes d) :=
    Inv.and (readDescBytes_inv hP d) (readDescBytes_regs r i0 d)
  unfold translateSigners
  split
  · exact Ret.pure (by simp)
  refine (Ret.of_inv (descs _ _ _)).bind fun lists _ => ?_
  refine Ret.bind (Ret.forIn_array _ _ _ (by simp) fun list signers known => ?_) fun signers known => Ret.pure known
  refine (Ret.of_inv (descs _ _ _)).bind fun seedDescs _ => ?_
  refine Ret.bind (Q := fun _ => True) (Ret.forIn_array _ _ _ trivial fun d seeds _ => ?_) fun seeds _ => ?_
  · exact (Ret.of_inv (bytes d)).bind fun _ _ => Ret.pure trivial
  dsimp only
  split
  · exact Ret.bind (Q := fun _ => False) Ret.throw fun _ h => h.elim
  · split
    · rename_i addr found
      refine Ret.pure ?_
      intro b hb x hx
      rcases Array.mem_push.mp hb with hb | rfl
      · exact known b hb x hx
      · exact derives program mem seeds none x (hx ▸ found)
    · exact Ret.bind (Q := fun _ => False) Ret.throw fun _ h => h.elim

open Lean Elab Tactic Meta in
/-- Substitute the outermost `let` of the program of the goal, and no other. -/
local elab "zeta_head" : tactic => withMainContext do
  let g ← getMainGoal
  let .app f m := (← instantiateMVars (← g.getType)).consumeMData | throwError "not a program"
  let .letE _ _ v b _ := m.consumeMData.headBeta | throwError "no `let`"
  replaceMainGoal [← g.replaceTargetDefEq (.app f (b.instantiate1 v))]

theorem invokeSignedCore_keeps (hP : CtxInv W P) (keys : ∀ t, P t → t.keys = K) (derives : Derives K S)
    (legit : Legit K S i0) (htop : Running P i0) {invoke : Invoker} (hinv : KeepsLegit K S P invoke) (abi : CpiAbi)
    (instrVa infosVa infoCnt seedsVa seedsCnt : Nat) :
    Inv (SyscallInv P r i0) (invokeSignedCore abi invoke instrVa infosVa infoCnt seedsVa seedsCnt) := by
  unfold invokeSignedCore
  refine Inv.bind (Inv.and (charge_inv hP _) (charge_regs r i0 _)) fun _ => ?_
  refine Inv.bind (Inv.and (translateInstruction_inv hP _ _) (translateInstruction_regs r i0 _ _)) fun ci => ?_
  refine bind_getCtx_J fun ctx hc hr hi => ?_
  have hk := keys _ hc
  split
  · rename_i callerProgram hprog
    have mem : callerProgram ∈ K := hk ▸ Array.mem_of_getElem? hprog
    refine (translateSigners_ret hP derives mem _ _).bind_inv fun signers known => ?_
    have callee : ∀ callee, prepareInstruction ctx.txn ctx.instr ci signers = .ok callee → Legit K S callee :=
      fun callee h => prepared_legit hk (hi ▸ legit) known h
    inv_let
    · intro _
      zeta_head
      split
      · rename_i c made
        refine (Ret.pure (Q := Legit K S) (callee c made)).bind_inv fun c lc => ?_
        inv_auto
        rename_i s hs hc
        exact ⟨hinv _ _ _ lc (hP.frame s.ctx.txn _ rfl rfl rfl hs), hc⟩
      · exact (Ret.throw_bind (R := fun _ => True)).inv
    · intro go rest
      split
      · exact (Ret.throw_bind (R := fun _ => True)).inv
      · exact rest _
  · exact Inv.throw _

theorem invokeSigned_keeps (hP : CtxInv W P) (keys : ∀ t, P t → t.keys = K) (derives : Derives K S)
    (legit : Legit K S i0) (htop : Running P i0) {invoke : Invoker} (hinv : KeepsLegit K S P invoke) (abi : CpiAbi)
    (instrVa infosVa infoCnt seedsVa seedsCnt : Nat) :
    Inv (SyscallInv P r i0) (invokeSigned abi invoke instrVa infosVa infoCnt seedsVa seedsCnt) := by
  unfold invokeSigned
  have sync : ∀ toMemory : Bool, Inv (SyscallInv P r i0) ((modify fun s : SysState =>
      if toMemory then
        { s with vm := { s.vm with
            toMachine := s.vm.toMachine.setMem
              (pushAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem) } }
      else
        { s with ctx := { s.ctx with
            txn := pullAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem } }) : SysM PUnit) := by
    intro toMemory
    apply Inv.modify
    intro s hs
    obtain ⟨hp, hc⟩ := hs
    split
    · exact ⟨hp, hc⟩
    · exact ⟨pullAccounts_keep hP _ _ _ (hc.2 ▸ htop) hp, hc⟩
  have core := invokeSignedCore_keeps (r := r) hP keys derives legit htop hinv abi instrVa infosVa infoCnt seedsVa seedsCnt
  inv_auto [sync, core]

/-- Every syscall keeps `P`, when an invoked instruction does whose signers may sign. -/
theorem table_keeps (hP : CtxInv W P) (keys : ∀ t, P t → t.keys = K) (derives : Derives K S)
    (legit : Legit K S i0) (htop : Running P i0) {invoke : Invoker} (hinv : KeepsLegit K S P invoke) :
    ∀ p ∈ table invoke, ∀ a b c d e, Inv (SyscallInv P r i0) (p.2 a b c d e) := by
  intro p hp a b c d e
  by_cases calls : p.1 = "sol_invoke_signed_c" ∨ p.1 = "sol_invoke_signed_rust"
  · simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hp
    repeat' rcases hp with hp | hp
    all_goals first
      | exact invokeSigned_keeps hP keys derives legit htop hinv _ _ _ _ _ _
      | exact absurd calls (by decide)
  · -- The others do not use the invoker.
    let still : Invoker := fun t _ cu => ⟨t, cu, .ok ()⟩
    refine table_inv (invoke := still) hP htop (fun _ _ _ h => h) p ?_ a b c d e
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    repeat' rcases hp with hp | hp
    all_goals first
      | (simp only [true_or, or_true]; done)
      | exact absurd (by first | exact .inl rfl | exact .inr rfl) calls

end Calls

/-! ## Running a program -/

section
variable {i0 : InstrInfo}

theorem syscallHandler_keeps (hP : CtxInv W P) (keys : ∀ t, P t → t.keys = K) (derives : Derives K S)
    (legit : Legit K S i0) (htop : Running P i0) {invoke : Invoker} (hinv : KeepsLegit K S P invoke) {r : Array RegionDesc}
    (f : FeatureSet) (memCfg : MemCfg) (key : U32) (s : VmState) (ctx : InvokeCtx)
    (h : InvokeInv P r i0 ctx) : InvokeInv P r i0 (syscallHandler f memCfg invoke key s ctx).env := by
  unfold syscallHandler
  split
  · exact h
  · rename_i name _
    split
    · exact h
    · rename_i sc hsc
      have hmem : (name, sc) ∈ Sys.table invoke := by
        unfold Sys.byName? at hsc
        simp only [Option.map_eq_some_iff] at hsc
        obtain ⟨p, hp, rfl⟩ := hsc
        have := List.mem_of_find?_eq_some hp
        have hname := List.find?_some hp
        simp only [beq_iff_eq] at hname
        rw [← hname]; exact this
      have hk := Calls.table_keeps (r := r) hP keys derives legit htop hinv (name, sc) hmem
      exact (hk ((s.getReg 1).toNat) ((s.getReg 2).toNat) ((s.getReg 3).toNat)
        ((s.getReg 4).toNat) ((s.getReg 5).toNat)).keep { vm := s, ctx, memCfg } h

theorem bpfExecute_keeps (hP : CtxInv W P) (keys : ∀ t, P t → t.keys = K) (derives : Derives K S)
    (legit : Legit K S i0) (htop : Running P i0) {invoke : Invoker} (hinv : KeepsLegit K S P invoke)
    (env : ExecEnv) (t : TxnCtx) (cu : Nat) (rp : ReadyProgram) (isDeprecated : Bool) (h : P t) :
    P (bpfExecute invoke env t i0 cu rp isDeprecated).txn := by
  unfold bpfExecute
  simp only [bpfReturn, Id.run, bind, pure]
  split
  · rename_i sr _
    have hk : ∀ (s : VmState) (ctx : InvokeCtx), ctx.txn = t → ctx.instr = i0 →
        P (run rp.program (syscallHandler env.features rp.program.memCfg invoke) s ctx).env.txn := by
      intro s ctx htxn hinstr
      unfold run
      exact (runFuel_env (Q := InvokeInv P ctx.regions i0) rp.program _
        (fun key s env' hq => syscallHandler_keeps hP keys derives legit htop hinv _ _ key s env' hq) _ s ctx
        ⟨htxn ▸ h, rfl, hinstr⟩).1
    repeat' split
    all_goals first
      | exact h
      | exact pullAccounts_keep hP _ _ _ htop (hk _ _ rfl rfl)
      | exact deserializeParameters_keep hP _ _ htop _ _ _ (pullAccounts_keep hP _ _ _ htop (hk _ _ rfl rfl))
  · exact h

end

/-! ## The upgradeable loader -/

namespace Loader
open Svm.LoaderV3
variable {instr : InstrInfo}

theorem invokeSystem_keeps (hP : CtxInv W P) (keys : ∀ t, P t → t.keys = K) (legit : Legit K S instr)
    (env : Env) (hinv : KeepsLegit K S P env.invoke) (data : ByteArray) (metas : Array CpiMeta) (signers : Array ByteArray)
    (known : ∀ b ∈ signers, ∀ x : Pubkey, b = x.bytes → S x) :
    Keeps P (invokeSystem instr env data metas signers) := by
  unfold invokeSystem
  apply Inv.bind_get
  intro s hs
  dsimp only
  split
  · exact Inv.throw _
  · rename_i callee made
    have lc := prepared_legit (keys _ hs) legit known made
    refine Inv.bind (Inv.set (hinv _ _ _ lc (hP.frame s.txn _ rfl rfl rfl hs))) fun _ => ?_
    split
    · exact Inv.throw _
    · exact Inv.pure _

theorem programDataAddress_may {loader program : Pubkey} (derives : Derives K S) (mem : loader ∈ K)
    {derived : ByteArray} (h : programDataAddress loader program = some derived) :
    ∀ b ∈ #[derived], ∀ x : Pubkey, b = x.bytes → S x := by
  intro b hb x hx
  obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some h
  simp only [List.mem_toArray, List.mem_singleton] at hb
  exact derives loader mem _ _ x (by rw [hn, ← hx, hb])

/-! What does not invoke anything keeps `P` with any invoker. -/

/-- The loader's environment with an invoker that does nothing. -/
def still (env : Env) : Env := { env with invoke := fun t _ cu => ⟨t, cu, .ok ()⟩ }

theorem still_keeps (env : Env) : InvokerKeeps P (still env).invoke := fun _ _ _ h => h

theorem rentOf_keeps (hP : CtxInv W P) (env : Env) : Keeps P (rentOf env) := rentOf_inv hP (still env) (still_keeps env)
theorem clockSlot_keeps (hP : CtxInv W P) (env : Env) : Keeps P (clockSlot env) := clockSlot_inv hP (still env) (still_keeps env)
theorem setExecutable_keeps (hP : CtxInv W P) (htop : Running P instr) (env : Env) (i : Nat) :
    Keeps P (setExecutable instr env i) := setExecutable_inv hP instr (still env) i htop (still_keeps env)
theorem deployProgram_keeps (hP : CtxInv W P) (env : Env) (elf : ByteArray) (v3 : Bool) :
    Keeps P (deployProgram env elf v3) := deployProgram_inv hP (still env) elf v3 (still_keeps env)
theorem upgrade_keeps (hP : CtxInv W P) (htop : Running P instr) (env : Env) (loader : Pubkey) :
    Keeps P (upgrade instr env loader) := upgrade_inv hP instr (still env) loader htop (still_keeps env)
theorem setAuthority_keeps (hP : CtxInv W P) (htop : Running P instr) (env : Env) :
    Keeps P (setAuthority instr env) := setAuthority_inv hP instr (still env) htop (still_keeps env)
theorem close_keeps (hP : CtxInv W P) (htop : Running P instr) (env : Env) (loader : Pubkey) :
    Keeps P (close instr env loader) := close_inv hP instr (still env) loader htop (still_keeps env)

attribute [-inv] invokeSystem_inv deployWithMaxDataLen_inv extendProgram_inv process_inv rentOf_inv clockSlot_inv
  setExecutable_inv deployProgram_inv upgrade_inv setAuthority_inv close_inv

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem deploy_keeps (hP : CtxInv W P) (keys : ∀ t, P t → t.keys = K) (derives : Derives K S) (legit : Legit K S instr)
    (htop : Running P instr) (env : Env) (hinv : KeepsLegit K S P env.invoke) {loader : Pubkey} (mem : loader ∈ K) (n : Nat) :
    Keeps P (deployWithMaxDataLen instr env loader n) := by
  unfold deployWithMaxDataLen
  inv_auto [invokeSystem_keeps hP keys legit env hinv, rentOf_keeps hP env, clockSlot_keeps hP env,
    setExecutable_keeps hP htop env, deployProgram_keeps hP env]
  all_goals exact programDataAddress_may derives mem (by with_reducible assumption) _ ‹_› _ ‹_›

theorem extend_keeps (hP : CtxInv W P) (keys : ∀ t, P t → t.keys = K) (legit : Legit K S instr)
    (htop : Running P instr) (env : Env) (hinv : KeepsLegit K S P env.invoke) (loader : Pubkey) (n : Nat) :
    Keeps P (extendProgram instr env loader n) := by
  unfold extendProgram
  inv_auto [invokeSystem_keeps hP keys legit env hinv, rentOf_keeps hP env, clockSlot_keeps hP env,
    setExecutable_keeps hP htop env, deployProgram_keeps hP env]
  all_goals exact absurd ‹_ ∈ #[]› (Array.not_mem_empty _)

theorem process_keeps (hP : CtxInv W P) (keys : ∀ t, P t → t.keys = K) (derives : Derives K S) (legit : Legit K S instr)
    (htop : Running P instr) (env : Env) (hinv : KeepsLegit K S P env.invoke) : Keeps P (process instr env) := by
  unfold process
  inv_auto [deploy_keeps hP keys derives legit htop env hinv, extend_keeps hP keys legit htop env hinv,
    upgrade_keeps hP htop env, setAuthority_keeps hP htop env, close_keeps hP htop env]
  all_goals exact keys _ ‹P _› ▸ Array.mem_of_getElem? (by assumption)

end Loader

/-! ## One instruction, with all that it invokes -/

section
variable {i : Nat} {w : Account} {k : Pubkey}

/-- What every instruction keeps: the keys, the system program's account native, and the wallet. -/
def Held (K : Array Pubkey) (i : Nat) (w : Account) (t : TxnCtx) : Prop := PinnedSystem K t ∧ Whole i w t

theorem Held.frame {t t' : TxnCtx} (ha : t'.accounts = t.accounts) (hk : t'.keys = t.keys) (h : Held K i w t) :
    Held K i w t' :=
  ⟨⟨hk.trans h.1.keys, fun j prog hj hp => h.1.native j prog (hk ▸ hj) (ha ▸ hp)⟩, by unfold Whole; rw [ha]; exact h.2⟩

theorem running_frame {t : TxnCtx} {f : InstrFrame} {fs : List InstrFrame} (keys : t.keys = K) (st : t.stack = f :: fs) :
    t.running = K[f.instr.programIdx]? := by
  simp [TxnCtx.running, st, keys]

/-- Only the owner takes lamports from an account or changes its owner or its data, and a wallet's owner is the system
program: every other program keeps a wallet. -/
theorem held_ctx (u : Unsigned K S i k w) (noLoader : Pubkey.nativeLoader ∉ K) (notSysvar : k ≠ Pubkey.sysvarInstructions)
    {f : InstrFrame} (fs : List InstrFrame) (other : K[f.instr.programIdx]? ≠ some Pubkey.systemProgram) :
    CtxInv W (Framed (Held K i w) (f :: fs)) where
  frame := by
    intro t t' ha hk hs ⟨⟨pin, wh⟩, st⟩
    exact ⟨⟨(PinnedSystem.inv (W := W) noLoader).frame t t' ha hk pin, by unfold Whole; rw [ha]; exact wh⟩, hs.trans st⟩
  store := by
    intro t idx a allowed _ ⟨⟨pin, wh⟩, st⟩
    refine ⟨⟨(PinnedSystem.inv (W := fun _ _ _ => True) noLoader).store t idx a allowed (fun _ _ _ _ => trivial) pin, ?_⟩, st⟩
    by_cases ne : idx = i
    · subst ne
      obtain ⟨l, hl, hacc⟩ := wh
      have lt := (Array.getElem?_eq_some_iff.mp hacc).choose
      have notRun : t.running ≠ some ({ w with lamports := l } : Account).owner := by
        rw [running_frame pin.keys st, show ({ w with lamports := l } : Account).owner = Pubkey.systemProgram from u.owner]
        exact other
      obtain ⟨exe, rest⟩ := allowed _ hacc
      have exe : a.executable = w.executable := exe.resolve_right fun h => notRun h.2.1
      rcases rest with ⟨hd, ho, hle⟩ | ⟨run, _⟩ | sysvar
      · refine ⟨a.lamports, Nat.le_trans hl hle, ?_⟩
        have : a = { w with lamports := a.lamports } := by
          obtain ⟨_, _, _, _⟩ := a
          simp only at hd ho exe
          simp [hd, ho, exe]
        rw [← this]
        simp [TxnCtx.setAccount, Array.set!_eq_setIfInBounds, lt]
      · exact absurd run notRun
      · rw [pin.keys, u.key] at sysvar
        exact absurd (Option.some.inj sysvar) notSysvar
    · exact wh.set_ne ne

theorem loaders_not_system : bpfLoaders.contains Pubkey.systemProgram = false := by decide

/-- Running the program that an instruction names keeps the wallet. -/
theorem dispatch_keeps (u : Unsigned K S i k w) (noLoader : Pubkey.nativeLoader ∉ K) (notSysvar : k ≠ Pubkey.sysvarInstructions)
    (derives : Derives K S) {f : InstrFrame} (fs : List InstrFrame) (legit : Legit K S f.instr) {invoke : Invoker}
    (hinv : KeepsLegit K S (Framed (Held K i w) (f :: fs)) invoke) (env : ExecEnv) (t : TxnCtx) (cu : Nat)
    (h : Framed (Held K i w) (f :: fs) t) : Framed (Held K i w) (f :: fs) (dispatch invoke env t f.instr cu).txn := by
  have h' : Framed (Held K i w) (f :: fs) { t with returnData := {} } := ⟨Held.frame (t := t) rfl rfl h.1, h.2⟩
  have pin := h.1.1
  unfold dispatch
  simp only []
  split
  · rename_i key prog hkey hprog
    have named : K[f.instr.programIdx]? = some key := by rw [← pin.keys]; exact hkey
    split
    · exact h
    split
    · exact h
    rename_i c hc
    by_cases sys : key = Pubkey.systemProgram
    · -- The system program: its own code runs.
      have nat : prog.owner = Pubkey.nativeLoader :=
        pin.native f.instr.programIdx prog (by rw [pin.keys, named, sys]) hprog
      simp only [nat, ite_true, Option.some.injEq] at hc
      rw [sys] at hc
      subst hc
      simp only [loaders_not_system, Bool.false_eq_true, ite_false, ite_true,
        show Pubkey.systemProgram ≠ Pubkey.computeBudgetProgram by decide]
      split
      · exact h'
      · rename_i left _
        let senv : System.Env :=
          { sysvars := env.sysvars, lastBlockhash := env.lastBlockhash
            allowPrefund := env.features.active .create_account_allow_prefund }
        have pinned := ((System.execute_inv ((PinnedSystem.inv (K := K) noLoader).framed (f :: fs)) (Framed.onTop f fs) senv rfl
          f.instr.data).keep ({ t with returnData := {} }, f.instr) ⟨⟨h'.1.1, h.2⟩, rfl⟩).1
        have own := ((system_ret u legit senv f.instr.data).out ({ t with returnData := {} }, f.instr) ⟨pin.keys, rfl, h.1.2⟩).1
        exact ⟨⟨pinned.1, own.2.2⟩, pinned.2⟩
    · -- Any other program does not own the wallet.
      have other : K[f.instr.programIdx]? ≠ some Pubkey.systemProgram := by
        rw [named]; exact fun e => sys (Option.some.inj e)
      have hP : CtxInv (fun _ _ _ => True) (Framed (Held K i w) (f :: fs)) := held_ctx u noLoader notSysvar fs other
      have keys : ∀ t, Framed (Held K i w) (f :: fs) t → t.keys = K := fun _ h => h.1.1.keys
      have top : Running (Framed (Held K i w) (f :: fs)) f.instr :=
        ⟨Framed.onTop f fs, fun _ t h => by rw [running_frame h.1.1.keys h.2]; exact other⟩
      split
      · unfold bpfLoaderExecute
        simp only [Id.run, pure, executeImage]
        repeat' split
        all_goals first
          | exact h'
          | exact bpfExecute_keeps hP keys derives legit top hinv _ _ _ _ _ h'
          | exact (Loader.process_keeps hP keys derives legit top
              { features := env.features, slot := env.slot, sysvars := env.sysvars, invoke } hinv).keep_of_eq
                (by assumption) h'
      · rename_i loader
        split
        · split <;> exact h'
        · split
          · rename_i isSys
            exfalso
            split at hc
            · exact sys ((Option.some.inj hc).trans isSys)
            · split at hc
              · rename_i one
                rw [Option.some.inj hc, isSys] at one
                exact absurd one (by decide)
              · cases hc
          · split
            · exact (Vote.process_inv hP f.instr _ top).keep _ h'
            · split
              · exact ZkElGamal.execute_keeps hP _ _ f.instr top cu h'
              · exact h
  · exact h

/-- **An instruction whose signers may sign keeps the wallet**, whatever it invokes. -/
theorem executeInstrN_keeps (u : Unsigned K S i k w) (noLoader : Pubkey.nativeLoader ∉ K)
    (notSysvar : k ≠ Pubkey.sysvarInstructions) (derives : Derives K S) (env : ExecEnv) :
    ∀ free fs, KeepsLegit K S (Framed (Held K i w) fs) (executeInstrN free env) := by
  intro free
  induction free with
  | zero =>
    intro fs t instr cu _ h
    unfold executeInstrN
    split <;> exact h
  | succ n ih =>
    intro fs t instr cu legit h
    unfold executeInstrN
    split
    · exact h
    · rename_i t1 hpush
      let f : InstrFrame := { instr, startLamports := t.instrLamports instr }
      have h0 : Framed (PinnedSystem K) (f :: fs) { t with stack := f :: t.stack } :=
        ⟨(PinnedSystem.inv (W := fun _ _ _ => True) noLoader).frame t _ rfl rfl h.1.1, by rw [h.2]⟩
      have h1 : Framed (Held K i w) (f :: fs) t1 := by
        rw [TxnCtx.push_ok hpush]
        have p := TxnCtx.markCurrentInstr_keep
          ((PinnedSystem.inv (W := fun _ _ _ => True) noLoader).framed (f :: fs)) t.currentIdx h0
        refine ⟨⟨p.1, ?_⟩, p.2⟩
        obtain ⟨l, hl, hacc⟩ := h.1.2
        refine ⟨l, hl, ?_⟩
        rw [TxnCtx.markCurrentInstr_get_ne _ _ i ?_]
        · exact hacc
        · change t.keys[i]? ≠ _
          rw [h.1.1.keys, u.key]
          exact fun e => notSysvar (Option.some.inj e)
      have h2 := dispatch_keeps u noLoader notSysvar derives fs legit (ih (f :: fs)) env t1 cu h1
      have h3 : Framed (Held K i w) fs (dispatch (executeInstrN n env) env t1 instr cu).txn.pop.1 := by
        generalize (dispatch (executeInstrN n env) env t1 instr cu).txn = tt at h2
        unfold TxnCtx.pop
        rw [h2.2]
        exact ⟨Held.frame (t := tt) rfl rfl h2.1, rfl⟩
      simp only []
      split <;> exact h3

/-- The instructions of a transaction keep the wallet. -/
theorem runInstructions_keeps (u : Unsigned K S i k w) (noLoader : Pubkey.nativeLoader ∉ K)
    (notSysvar : k ≠ Pubkey.sysvarInstructions) (derives : Derives K S) (env : ExecEnv) (tx : Txn) (writable : Array Bool)
    (legit : ∀ ix, Legit K S (tx.instrInfo writable ix)) (fs : List InstrFrame) :
    ∀ (fuel : Nat) (t : TxnCtx) (cu j : Nat), Framed (Held K i w) fs t →
      Framed (Held K i w) fs (runInstructions env tx writable t cu j fuel).txn := by
  intro fuel
  induction fuel with
  | zero => intro t cu j h; unfold runInstructions; exact h
  | succ n ih =>
    intro t cu j h
    unfold runInstructions
    split
    · exact h
    · rename_i ix _
      have ho : Framed (Held K i w) fs (executeTopLevel env t (tx.instrInfo writable ix) cu j).txn :=
        executeInstrN_keeps u noLoader notSysvar derives env _ fs _ _ cu (legit ix) ⟨Held.frame (t := t) rfl rfl h.1, h.2⟩
      simp only []
      split
      · exact ho
      · exact ih _ _ _ ho

end

/-! ## A transaction -/

/-- `k` is one of the keys that the transaction is signed with: the first `numSignatures` of its message. -/
def Signer (tx : Txn) (k : Pubkey) : Prop := ∃ i < tx.numSignatures, tx.staticKeys[i]? = some k

/-- `k` is an address that one of the accounts `keys`, as a program, derives from seeds. `invoke_signed` lets the program that
runs sign for such an address, and a program that runs in a transaction is one of its accounts. -/
def DerivedFrom (keys : Array Pubkey) (k : Pubkey) : Prop :=
  ∃ program ∈ keys, ∃ seeds bump, derivePda program.bytes seeds bump = some k.bytes

/-- All who can sign in the transaction. -/
def MaySign (tx : Txn) (keys : Array Pubkey) (k : Pubkey) : Prop := Signer tx k ∨ DerivedFrom keys k

/-- `k` is the address that the system program makes of a base key, a seed and an owner, and the base key can sign. For
such an address the system program takes the base key's signature (`TransferWithSeed`, `AssignWithSeed`, `AllocateWithSeed`,
`CreateAccountWithSeed`). -/
def SeededFrom (tx : Txn) (keys : Array Pubkey) (k : Pubkey) : Prop :=
  ∃ base seed owner, MaySign tx keys base ∧ System.addressWithSeed base seed owner = .ok k

/-- What a wallet is: the system program's, with no data. -/
def Wallet (a : Account) : Prop := a.owner = Pubkey.systemProgram ∧ a.data.size = 0

/-- The first `numSignatures` keys of the message are there, and there is a first: the fee payer. -/
def WellSigned (tx : Txn) : Prop := 0 < tx.numSignatures ∧ tx.numSignatures ≤ tx.staticKeys.size

/-- **A transaction in which nobody signs for a wallet leaves it a wallet, with no fewer lamports.** Whatever its programs
do: the owner stays the system program, no data is put there, and nothing is taken.

`noLoader` and `native` say that the system program's address runs the system program: its account is the native loader's,
as on every cluster, and the transaction does not name the native loader. -/
theorem wallet_kept {b next : SlotBank} {tx : Txn} {a : Admitted} {o : TxnOutcome} {k : Pubkey}
    (ha : admitTxn b.toBank tx = .ok a) (ran : executeTxn b.toBank tx = .ok o) (run : b.commit tx o = .ok next)
    (signed : WellSigned tx) (noLoader : Pubkey.nativeLoader ∉ a.keys)
    (native : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (wallet : Wallet (b.get k)) (own : ¬MaySign tx a.keys k) (seeded : ¬SeededFrom tx a.keys k) :
    Wallet (next.get k) ∧ (b.get k).lamports ≤ (next.get k).lamports := by
  have same (h : next.account k = b.account k) : Wallet (next.get k) ∧ (b.get k).lamports ≤ (next.get k).lamports := by
    have : next.get k = b.get k := by unfold SlotBank.get; rw [h]
    exact ⟨this ▸ wallet, by rw [this]; exact Nat.le_refl _⟩
  have fa := admitTxn_facts ha
  have inc := executeTxn_included ha ran (SlotBank.commit_ok_not_rejected run)
  by_cases mem : k ∉ a.keys
  · exact same (SlotBank.commit_account b tx o k (by rw [inc.keys]; exact mem) run)
  have mem := Classical.not_not.mp mem
  obtain ⟨i, lt, hi⟩ := Array.getElem_of_mem mem
  have hk : a.keys[i]? = some k := by rw [Array.getElem?_eq_getElem lt, hi]
  -- A signer's position is that of a signer's key.
  have signer {j : Nat} {x : Pubkey} (hj : a.keys[j]? = some x) (s : tx.isSigner j = true) : Signer tx x := by
    have s : j < tx.numSignatures := of_decide_eq_true s
    exact ⟨j, s, by rw [← fa.key_static (Nat.lt_of_lt_of_le s signed.2)]; exact hj⟩
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact own (.inl (signer hk (decide_eq_true signed.1)))
  by_cases sysvar : k = Pubkey.sysvarInstructions
  · -- Nobody may write the instructions sysvar.
    have ro := admitted_reserved ha hk (sysvar ▸ (by decide : Pubkey.sysvarInstructions ∈ reservedKeys))
    refine same ?_
    rw [SlotBank.commit_ok_accounts run]
    refine SlotBank.commit_unwritten b tx o k fun j hj => ?_
    rw [inc.keys] at hj
    cases getElem?_inj_of_nodup fa.nodup hk hj
    refine ⟨hi0, by rw [inc.writable, ro]; simp, fun n hn e => ?_⟩
    obtain ⟨_, _, _, _, _, hw⟩ := nonceUse_shape (fa.nonceUse_eq (inc.nonce ▸ hn))
    simp [Array.getD_eq_getD_getElem?, e, ro] at hw
  have hnonce : ∀ n, a.nonce = some n → n.index ≠ i := by
    -- A nonce account has data.
    rintro n hn rfl
    obtain ⟨acct, _, hacc, stored, _⟩ := nonceUse_some (fa.nonceUse_eq hn)
    rw [fa.account hk] at hacc
    cases hacc
    have := (storedNonce_bytes stored).minSize
    have small : ((b.toBank.account k).getD emptyAccount).data.size = 0 := wallet.2
    omega
  by_cases ok : o.error = none
  · -- It succeeded: the account is what the instructions left, if the transaction may write it.
    have suc := inc.success ok
    have stored := SlotBank.commit_success_at b tx o ok (inc.keys ▸ fa.nodup) (show o.keys[i]? = some k by rw [inc.keys]; exact hk)
    rw [← SlotBank.commit_ok_accounts run] at stored
    unfold TxnOutcome.storedAt at stored
    split at stored
    case h_2 => exact same stored
    rename_i new left _
    rw [suc.after] at left
    let S := MaySign tx a.keys
    have u : Unsigned a.keys S i k (b.get k) :=
      ⟨hk, own, fun base seed owner hb he => seeded ⟨base, seed, owner, hb, he⟩, wallet.2, wallet.1⟩
    have derives : Derives a.keys S := fun program hp seeds bump x h => .inr ⟨program, hp, seeds, bump, h⟩
    have legit : ∀ ix, Legit a.keys S (tx.instrInfo a.writable ix) := fun ix ia hia s x hx =>
      .inl (signer hx (by rw [← tx.instrInfo_signer a.writable ix hia]; exact s))
    have start : Framed (Held a.keys i (b.get k)) [] (a.instructionContext tx o.feePayerLamports) := by
      refine ⟨⟨⟨rfl, fun j prog hj hp => ?_⟩, (b.get k).lamports, Nat.le_refl _, ?_⟩, rfl⟩
      · rw [Admitted.instructionContext_slot ha _ (i := j) (key := Pubkey.systemProgram) hj] at hp
        simp only [system_ne_sysvarInstructions, ite_false, Option.some.injEq] at hp
        rw [← hp]
        split <;> exact native
      · rw [Admitted.instructionContext_slot ha _ hk]
        simp only [sysvar, hi0, ite_false]
        rfl
    obtain ⟨⟨_, l, hl, there⟩, _⟩ := runInstructions_keeps u noLoader sysvar derives
      (a.executionEnv b.toBank (a.instructionContext tx o.feePayerLamports).accounts) tx a.writable legit []
      tx.instrs.size _ a.budget.unitLimit 0 start
    change (a.execution b.toBank tx o.feePayerLamports).txn.accounts[i]? = _ at there
    rw [there] at left
    cases left
    unfold Account.stored? at stored
    split at stored
    · -- An account left without lamports is gone, and this one had none.
      rename_i none
      have gone : next.get k = emptyAccount := by simp only [SlotBank.get, stored, Option.getD_none]
      rw [gone]
      exact ⟨⟨rfl, rfl⟩, Nat.le_trans hl (Nat.le_of_eq none)⟩
    · have now : next.get k = { b.get k with lamports := l } := by simp only [SlotBank.get, stored, Option.getD_some]
      rw [now]
      exact ⟨wallet, hl⟩
  · -- It failed: only the fee payer and the nonce account are stored.
    refine same ?_
    rw [SlotBank.commit_ok_accounts run]
    refine SlotBank.commit_failed_untouched b tx o k (by cases h : o.error <;> simp_all) ?_ ?_
    · rw [inc.keys]
      exact fun h0 => hi0 (getElem?_inj_of_nodup fa.nodup hk h0)
    · intro n hn
      rw [inc.keys]
      exact fun hnk => hnonce n (inc.nonce ▸ hn) (getElem?_inj_of_nodup fa.nodup hnk hk)

/-- **A wallet's lamports fall only when it signed.** Either its key is one of those that the transaction is signed with (as
the fee payer's is), or it is an address that a program among the transaction's accounts derives from seeds, or it is the
address of a base key and a seed, and one of the first two holds of the base key. -/
theorem debit_signed {b next : SlotBank} {tx : Txn} {a : Admitted} {o : TxnOutcome} {k : Pubkey}
    (ha : admitTxn b.toBank tx = .ok a) (ran : executeTxn b.toBank tx = .ok o) (run : b.commit tx o = .ok next)
    (signed : WellSigned tx) (noLoader : Pubkey.nativeLoader ∉ a.keys)
    (native : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (wallet : Wallet (b.get k)) (less : (next.get k).lamports < (b.get k).lamports) :
    Signer tx k ∨ DerivedFrom a.keys k ∨ SeededFrom tx a.keys k := by
  apply Classical.byContradiction
  intro no
  simp only [not_or] at no
  exact Nat.not_le_of_lt less
    (wallet_kept ha ran run signed noLoader native wallet (not_or.mpr ⟨no.1, no.2.1⟩) no.2.2).2

/-- **A wallet gets another owner, or data, only when it signed**, in the same sense. -/
theorem taken_signed {b next : SlotBank} {tx : Txn} {a : Admitted} {o : TxnOutcome} {k : Pubkey}
    (ha : admitTxn b.toBank tx = .ok a) (ran : executeTxn b.toBank tx = .ok o) (run : b.commit tx o = .ok next)
    (signed : WellSigned tx) (noLoader : Pubkey.nativeLoader ∉ a.keys)
    (native : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (wallet : Wallet (b.get k)) (taken : ¬Wallet (next.get k)) :
    Signer tx k ∨ DerivedFrom a.keys k ∨ SeededFrom tx a.keys k := by
  apply Classical.byContradiction
  intro no
  simp only [not_or] at no
  exact taken (wallet_kept ha ran run signed noLoader native wallet (not_or.mpr ⟨no.1, no.2.1⟩) no.2.2).1

/-- When no program among the transaction's accounts derives the wallet's address, and it is no address of a base key that can
sign, a loss of lamports means that the transaction is signed with the wallet's key. -/
theorem debit_signer {b next : SlotBank} {tx : Txn} {a : Admitted} {o : TxnOutcome} {k : Pubkey}
    (ha : admitTxn b.toBank tx = .ok a) (ran : executeTxn b.toBank tx = .ok o) (run : b.commit tx o = .ok next)
    (signed : WellSigned tx) (noLoader : Pubkey.nativeLoader ∉ a.keys)
    (native : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (wallet : Wallet (b.get k)) (derived : ¬DerivedFrom a.keys k) (seeded : ¬SeededFrom tx a.keys k)
    (less : (next.get k).lamports < (b.get k).lamports) : Signer tx k :=
  (debit_signed ha ran run signed noLoader native wallet less).resolve_right (not_or.mpr ⟨derived, seeded⟩)

/-! ## A key pair's wallet -/

/-- No program derives a point of the curve, which every public key is. -/
theorem not_derived {keys : Array Pubkey} {k : Pubkey} (point : Crypto.Ed25519.isOnCurve k.bytes = true) :
    ¬DerivedFrom keys k := by
  rintro ⟨program, _, seeds, bump, h⟩
  unfold derivePda at h
  dsimp only at h
  generalize Crypto.Sha256.hash _ = digest at h
  by_cases on : Crypto.Ed25519.isOnCurve digest = true
  · simp only [on, ite_true, ite_self, reduceCtorEq] at h
  · simp only [on, Bool.false_eq_true, ite_false, Option.ite_none_left_eq_some, Option.some.injEq] at h
    exact on (h.2 ▸ point)

/-- A transaction as it came in a packet has the keys that it says it is signed with. -/
theorem packet_signed {raw : ByteArray} (v : Wire.VerifiedTxn raw) : WellSigned v.txn := by
  have h := v.authenticated
  simp only [Wire.Signed.authenticated, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.2, ?_⟩
  obtain ⟨_, _, _, hk, _⟩ := v.signer_verified (i := v.txn.numSignatures - 1)
    (decide_eq_true (Nat.sub_lt h.1.2 Nat.one_pos))
  have := (Array.getElem?_eq_some_iff.mp hk).choose
  omega

/-- **Only its owner's signature takes lamports from a key pair's wallet.** The transaction came in a packet whose
signatures the runtime checked (`Wire.verify`), and the wallet's address is a point of the curve, as every public key is. If
the wallet lost lamports, the packet has a signature of its message that verifies under the wallet's key. The other case is
an address that somebody made of a base key, a seed and an owner (`System.addressWithSeed`, a hash) and that happens to be a
point too. -/
theorem debit_verified {raw : ByteArray} (v : Wire.VerifiedTxn raw) {b next : SlotBank} {a : Admitted} {o : TxnOutcome}
    {k : Pubkey} (ha : admitTxn b.toBank v.txn = .ok a) (ran : executeTxn b.toBank v.txn = .ok o)
    (run : b.commit v.txn o = .ok next) (noLoader : Pubkey.nativeLoader ∉ a.keys)
    (native : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (wallet : Wallet (b.get k)) (point : Crypto.Ed25519.isOnCurve k.bytes = true)
    (less : (next.get k).lamports < (b.get k).lamports) :
    (∃ (i : Nat) (sig : ByteArray), v.signatures[i]? = some sig ∧ v.txn.staticKeys[i]? = some k ∧
      Wire.verifySignature v.message sig k.bytes = true) ∨ SeededFrom v.txn a.keys k := by
  rcases debit_signed ha ran run (packet_signed v) noLoader native wallet less with ⟨i, lt, hi⟩ | derived | seeded
  · obtain ⟨sig, k', hs, hk, ok⟩ := v.signer_verified (i := i) (decide_eq_true lt)
    rw [hi] at hk
    cases hk
    exact .inl ⟨i, sig, hs, hi, ok⟩
  · exact absurd derived (not_derived point)
  · exact .inr seeded

#assert_std_axioms wallet_kept debit_signed taken_signed debit_signer not_derived packet_signed debit_verified

end SolanaLift.WalletSigns
