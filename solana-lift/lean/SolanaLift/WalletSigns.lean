-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvLeaf
import Svm.Proof.Foreign
import Svm.Proof.Privilege
import Dsig.Tactics.StdAxioms

/-!
# A wallet's lamports fall only when it signed

A wallet is an account that the system program owns and that has no data. The theorems are about any transaction that the
runtime specification `Svm` executes and commits, whatever programs it runs and however they invoke each other.

* `wallet_kept`: a wallet that nobody signs for stays a wallet, with no fewer lamports.
* `debit_signed`, `taken_signed`: so a wallet that lost lamports, or got another owner or data, was signed for, in one of
  three ways. Its key signed the transaction (`Signer`; the fee payer's is one of these). Or a program signed for it when it
  invoked (`ProgramSigned`). Or the system program ran an instruction that names a base key and a seed which make the address,
  and the base key signed (`BaseSigned`).
* `debit_verified`: for a key pair's wallet and a transaction that came in a packet, the first is a signature that the runtime
  verified under the wallet's key, and the second is closed, for no program derives a point of the curve.
* `debit_verified_plain`: when the run has no instruction with a seed, that signature is the only way.

The last two ways are about the instructions that the run started, which the runtime writes down in the transaction's trace
(`record`): one of them must mark the address as a signer, or carry the base key, seed and owner in its data. That some seeds
make an address says nothing, for with a free choice of them nearly every address has some.

`Svm.SlotBank.commit_changed` says who owned an account that lost lamports. Every wallet has the same owner, so what
protects one is in the system program's own code: each of its instructions asks for a signature before it takes lamports
from an account or gives it space or an owner (`system_ret`). Other programs own no wallet (`held_ctx`), and an invoked
instruction has only the signers that its caller has or derives (`prepared_passed`).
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

/-! ## What an instruction says of its signers, and what a run's record says -/

variable {K : Array Pubkey} {S : Pubkey → Prop} {W : StoreRule} {P : TxnCtx → Prop}

/-- The instruction marks the key `x` as a signer. `K` are the keys of the transaction. -/
def Marks (K : Array Pubkey) (instr : InstrInfo) (x : Pubkey) : Prop :=
  ∃ ia ∈ instr.accounts, ia.isSigner = true ∧ K[ia.indexInTxn]? = some x

/-- The base key, the seed and the owner in an instruction for the system program, when it is one of the four that take a base
key's signature for the address made of the three. `TransferWithSeed` names its base key as its second account. -/
def seeds? (K : Array Pubkey) (instr : InstrInfo) : Option (Pubkey × ByteArray × Pubkey) :=
  match System.decode instr.data with
  | some (.createAccountWithSeed base seed _ _ owner) => some (base, seed, owner)
  | some (.allocateWithSeed base seed _ owner) => some (base, seed, owner)
  | some (.assignWithSeed base seed owner) => some (base, seed, owner)
  | some (.transferWithSeed _ seed owner) =>
    (instr.accounts[1]?.bind fun ia => K[ia.indexInTxn]?).map fun base => (base, seed, owner)
  | _ => none

/-- The instruction is for the system program, its data has a base key, a seed and an owner that make the address `k`, and it
marks that base key as a signer. -/
def SeedCall (K : Array Pubkey) (instr : InstrInfo) (k : Pubkey) : Prop :=
  K[instr.programIdx]? = some Pubkey.systemProgram ∧ ∃ base seed owner, seeds? K instr = some (base, seed, owner) ∧
    Marks K instr base ∧ System.addressWithSeed base seed owner = .ok k

/-- Every account that the instruction marks as a signer has a key in `S`. -/
def Legit (K : Array Pubkey) (S : Pubkey → Prop) (instr : InstrInfo) : Prop :=
  ∀ ia ∈ instr.accounts, ia.isSigner = true → ∀ x, K[ia.indexInTxn]? = some x → S x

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

/-- A wallet at `i` with the key `k`, which is not among the signers `S`. -/
structure Unsigned (K : Array Pubkey) (S : Pubkey → Prop) (i : Nat) (k : Pubkey) (w : Account) : Prop where
  key : K[i]? = some k
  own : ¬S k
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

omit u in
/-- An address checked against a base key, a seed and an owner that do not make the wallet's is not the wallet's. -/
theorem verifySeedAddress_ret (expected : Pubkey) {base : Pubkey} {seed : ByteArray} {owner : Pubkey}
    (seeded : S base → addressWithSeed base seed owner ≠ .ok k) :
    Ret (Own K i w i0) (verifySeedAddress expected base seed owner) (fun _ => S base → expected ≠ k) := by
  refine ⟨fun s hs => ⟨by rw [(verifySeedAddress_ro expected base seed owner).run s]; exact hs, fun _ e sb same => ?_⟩⟩
  unfold verifySeedAddress createWithSeed at e
  cases h : addressWithSeed base seed owner with
  | error _ => rw [h] at e; cases e
  | ok x =>
    rw [h] at e
    by_cases hx : x = expected
    · exact seeded sb (by rw [h, hx, same])
    · have : ((if x ≠ expected then custom errAddressWithSeedMismatch else pure () : System.M Unit).run.run s).1 = _ := e
      rw [ite_eq_left hx] at this
      cases this

omit u in
theorem createWithSeed_ret {base : Pubkey} {seed : ByteArray} {owner : Pubkey}
    (seeded : S base → addressWithSeed base seed owner ≠ .ok k) :
    Ret (Own K i w i0) (createWithSeed base seed owner) (fun x => S base → x ≠ k) := by
  unfold createWithSeed
  split
  · exact Ret.pure fun sb same => seeded sb (by rw [← same]; assumption)
  · exact Ret.throw

include legit

/-- **The system program takes nothing from a wallet that its instruction does not have a signature for**, and changes neither
its owner nor its data. -/
theorem system_ret (env : Env)
    (seeded : ∀ base seed owner, seeds? K i0 = some (base, seed, owner) → S base → addressWithSeed base seed owner ≠ .ok k) :
    Ret (Own K i w i0) (System.execute env i0.data) (fun _ => True) := by
  have own (x : Pubkey) (j : Nat) (h : ∃ ia, i0.accounts[j]? = some ia ∧ K[ia.indexInTxn]? = some x) :
      S x → Off i0 i j := fun sx => off_key u h fun e => u.own (e ▸ sx)
  unfold System.execute
  split
  · rename_i ix dec
    split
    · refine step (requireAccts_ro _) fun _ => (keyAt_ret 1).bind fun x hx => ?_
      exact createAccount_ret u legit _ _ _ _ _ _ (own x 1 hx)
    · sys [(keyAt_ret 0).bind fun x hx => ?_, transfer_ret u legit _ _ _,
        (allocateAndAssign_ret legit _ _ _ _ (own _ 0 (by assumption))).bind fun _ _ => ?_]
    · refine step (requireAccts_ro _) fun _ => step (acctAt_ro _) fun _ => (keyAt_ret 0).bind fun x hx => ?_
      exact assign_ret legit _ _ _ (own x 0 hx)
    · exact step (requireAccts_ro _) fun _ => transfer_ret u legit _ _ _
    · refine step (requireAccts_ro _) fun _ => (keyAt_ret 1).bind fun x hx => ?_
      refine (verifySeedAddress_ret x (seeded _ _ _ (by simp [seeds?, dec]))).bind fun _ ne => ?_
      exact createAccount_ret u legit _ _ _ _ _ _ fun sb => off_key u hx (ne sb)
    · exact advanceNonce_ret u env
    · exact withdrawNonce_ret u env _
    · exact initializeNonce_ret u env _
    · exact authorizeNonce_ret u _
    · refine step (requireAccts_ro _) fun _ => step (acctAt_ro _) fun _ => (keyAt_ret 0).bind fun x hx => ?_
      exact allocate_ret legit _ _ _ (own x 0 hx)
    · refine step (requireAccts_ro _) fun _ => step (acctAt_ro _) fun _ => (keyAt_ret 0).bind fun x hx => ?_
      refine (verifySeedAddress_ret x (seeded _ _ _ (by simp [seeds?, dec]))).bind fun _ ne => ?_
      exact allocateAndAssign_ret legit _ _ _ _ fun sb => off_key u hx (ne sb)
    · refine step (requireAccts_ro _) fun _ => step (acctAt_ro _) fun _ => (keyAt_ret 0).bind fun x hx => ?_
      refine (verifySeedAddress_ret x (seeded _ _ _ (by simp [seeds?, dec]))).bind fun _ ne => ?_
      exact assign_ret legit _ _ _ fun sb => off_key u hx (ne sb)
    · refine step (requireAccts_ro _) fun _ => (isSigner_ret 1).bind fun r hr => ?_
      split
      · sys []
      · rename_i yes
        refine (keyAt_ret 1).bind fun base hb => ?_
        have at1 : i0.accounts[1]?.bind (fun ia => K[ia.indexInTxn]?) = some base := by
          obtain ⟨ia, h1, h2⟩ := hb
          rw [h1]
          exact h2
        have sb : S base := by
          obtain ⟨ia, h1, h2⟩ := hb
          obtain ⟨ia', h1', yes'⟩ := hr (by simpa using yes)
          rw [h1] at h1'
          cases h1'
          exact legit ia (Array.mem_of_getElem? h1) yes' base h2
        refine (createWithSeed_ret (seeded _ _ _ (by simp only [seeds?, dec, at1, Option.map_some]))).bind fun x ne => (keyAt_ret 0).bind fun y hy => ?_
        by_cases same : x = y
        · subst same
          sys [transferVerified_ret _ _ (off_key u hy (ne sb))]
        · rw [ite_eq_left same]
          exact Ret.bind (Q := fun _ => False)
            (reads_ret (custom_reads _) fun _ _ _ e => by cases e) fun _ h => h.elim
    · exact upgradeNonce_ret u
  · exact Ret.throw

end

/-! ## The record of a run

The runtime writes every instruction that it starts into the transaction's trace: a top-level one in `beginTopLevel`, an
invoked one in the invoke syscalls and in the loader's `invokeSystem`. Nothing else writes there. -/

section
variable {t t' : TxnCtx} {instr : InstrInfo} {j n : Nat}

theorem setLamports_trace (h : t.setLamports instr j n = .ok t') : t'.trace = t.trace := by
  unfold TxnCtx.setLamports at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem setOwner_trace {o : Pubkey} (h : t.setOwner instr j o = .ok t') : t'.trace = t.trace := by
  unfold TxnCtx.setOwner at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem setDataLength_trace (h : t.setDataLength instr j n = .ok t') : t'.trace = t.trace := by
  unfold TxnCtx.setDataLength at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem setDataFromSlice_trace {d : ByteArray} (h : t.setDataFromSlice instr j d = .ok t') : t'.trace = t.trace := by
  unfold TxnCtx.setDataFromSlice at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem writeDataAt_trace {d : ByteArray} (h : t.writeDataAt instr j n d = .ok t') : t'.trace = t.trace := by
  obtain ⟨_, _, _, _, _, rfl⟩ := TxnCtx.writeDataAt_ok h
  rfl

theorem setExecutable_trace {m : Nat → Nat} {b : Bool} (h : t.setExecutable instr j m b = .ok t') : t'.trace = t.trace := by
  unfold TxnCtx.setExecutable at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | (cases h; rfl)

theorem markCurrentInstr_trace (t : TxnCtx) (n : Nat) : (t.markCurrentInstr n).trace = t.trace := by
  unfold TxnCtx.markCurrentInstr
  repeat' split
  all_goals rfl

theorem pullAccounts_trace (regions : Array RegionDesc) (instr : InstrInfo) (t : TxnCtx) (mem : Memory) :
    (pullAccounts regions instr t mem).trace = t.trace := by
  unfold pullAccounts
  refine Array.foldl_induction (motive := fun _ (t' : TxnCtx) => t'.trace = t.trace) ?_ ?_
  · rfl
  · intro i t' ht
    dsimp only
    split
    · exact ht
    · unfold TxnCtx.syncMappedData
      repeat' split
      all_goals exact ht

end

/-! The syscalls, except the two that invoke. -/

namespace Calls
open Svm.Sys

/-- The trace is `T`. -/
def Tr (T : Array TraceEntry) : SysState → Prop := fun s => s.ctx.txn.trace = T

variable (T : Array TraceEntry)

@[inv] theorem modifyCtx_tr (f : InvokeCtx → InvokeCtx) (h : ∀ c, (f c).txn.trace = c.txn.trace) : Inv (Tr T) (modifyCtx f) := by
  unfold modifyCtx
  apply Inv.modify
  intro s hs
  exact (h s.ctx).trans hs

derive_inv_for (Tr T) tr charge
derive_inv_for (Tr T) tr chargeMemOp
derive_inv_for (Tr T) tr setR0
derive_inv_for (Tr T) tr getCtx
derive_inv_for (Tr T) tr getMem
derive_inv_for (Tr T) tr setMem
derive_inv_for (Tr T) tr checkAlign
derive_inv_for (Tr T) tr finishTranslate
derive_inv_for (Tr T) tr ld
derive_inv_for (Tr T) tr touchSt
derive_inv_for (Tr T) tr st
derive_inv_for (Tr T) tr sliceLd
derive_inv_for (Tr T) tr sliceSt
derive_inv_for (Tr T) tr translateMut
derive_inv_for (Tr T) tr readBytes
derive_inv_for (Tr T) tr readSlice
derive_inv_for (Tr T) tr writeBytes
derive_inv_for (Tr T) tr writeSlice
derive_inv_for (Tr T) tr readSliceDescs
derive_inv_for (Tr T) tr readDescBytes
derive_inv_for (Tr T) tr abort
derive_inv_for (Tr T) tr translateString
derive_inv_for (Tr T) tr Sys.panic
derive_inv_for (Tr T) tr log
derive_inv_for (Tr T) tr log64
derive_inv_for (Tr T) tr logComputeUnits
derive_inv_for (Tr T) tr logPubkey
derive_inv_for (Tr T) tr logData
derive_inv_for (Tr T) tr allocFree
derive_inv_for (Tr T) tr memmoveCore
derive_inv_for (Tr T) tr memmove
derive_inv_for (Tr T) tr memcpy
derive_inv_for (Tr T) tr memcmp
derive_inv_for (Tr T) tr memset
derive_inv_for (Tr T) tr hashSyscall
derive_inv_for (Tr T) tr sha256
derive_inv_for (Tr T) tr keccak256
derive_inv_for (Tr T) tr sha512
derive_inv_for (Tr T) tr secp256k1Recover
derive_inv_for (Tr T) tr curveGroup
derive_inv_for (Tr T) tr writeCurveResult
derive_inv_for (Tr T) tr readCurveBytes
derive_inv_for (Tr T) tr curveValidatePoint
derive_inv_for (Tr T) tr curveGroupOp
derive_inv_for (Tr T) tr curveMultiscalarMul
derive_inv_for (Tr T) tr curveDecompress
derive_inv_for (Tr T) tr curvePairingMap
derive_inv_for (Tr T) tr bnSyscall
derive_inv_for (Tr T) tr altBn128GroupOp
derive_inv_for (Tr T) tr altBn128Compression
derive_inv_for (Tr T) tr poseidon
derive_inv_for (Tr T) tr bigModExp
derive_inv_for (Tr T) tr sysvarOut
derive_inv_for (Tr T) tr getClock
derive_inv_for (Tr T) tr getEpochSchedule
derive_inv_for (Tr T) tr getRent
derive_inv_for (Tr T) tr getLastRestartSlot
derive_inv_for (Tr T) tr getEpochRewards
derive_inv_for (Tr T) tr getEpochStake
derive_inv_for (Tr T) tr getSysvar
derive_inv_for (Tr T) tr getStackHeight
derive_inv_for (Tr T) tr getProcessedSiblingInstruction
derive_inv_for (Tr T) tr getReturnData
derive_inv_for (Tr T) tr setReturnData
derive_inv_for (Tr T) tr translatePdaInputs
derive_inv_for (Tr T) tr createProgramAddress
derive_inv_for (Tr T) tr tryFindProgramAddress
derive_inv_for (Tr T) tr pubkeyOf
derive_inv_for (Tr T) tr readPubkey
theorem liftTxn_tr {f : TxnCtx → Except InstrError TxnCtx} (h : ∀ t t', f t = .ok t' → t'.trace = t.trace) :
    Inv (Tr T) (liftTxn f) := by
  refine ⟨fun s hs => ?_⟩
  change Tr T ((match f s.ctx.txn with
    | .ok t => modifyCtx fun c => { c with txn := t }
    | .error e => fail (.instr e) : SysM Unit).run.run s).2
  cases e : f s.ctx.txn with
  | ok t => exact (h _ _ e).trans hs
  | error _ => exact hs

@[inv] theorem liftTxn_setLamports_tr (instr : InstrInfo) (i l : Nat) : Inv (Tr T) (liftTxn (·.setLamports instr i l)) :=
  liftTxn_tr T fun _ _ => setLamports_trace
@[inv] theorem liftTxn_setOwner_tr (instr : InstrInfo) (i : Nat) (o : Pubkey) : Inv (Tr T) (liftTxn (·.setOwner instr i o)) :=
  liftTxn_tr T fun _ _ => setOwner_trace
@[inv] theorem liftTxn_setDataLength_tr (instr : InstrInfo) (i n : Nat) : Inv (Tr T) (liftTxn (·.setDataLength instr i n)) :=
  liftTxn_tr T fun _ _ => setDataLength_trace
@[inv] theorem liftTxn_setDataFromSlice_tr (instr : InstrInfo) (i : Nat) (d : ByteArray) :
    Inv (Tr T) (liftTxn (·.setDataFromSlice instr i d)) := liftTxn_tr T fun _ _ => setDataFromSlice_trace

derive_inv_for (Tr T) tr loadU64
derive_inv_for (Tr T) tr storeU64
derive_inv_for (Tr T) tr translateInstruction
derive_inv_for (Tr T) tr translateSigners
derive_inv_for (Tr T) tr readSerialized
derive_inv_for (Tr T) tr writeSerialized
derive_inv_for (Tr T) tr zeroSerialized
set_option maxHeartbeats 1000000 in
derive_inv_for (Tr T) tr translateCallerAccount
derive_inv_for (Tr T) tr translateAccounts
derive_inv_for (Tr T) tr updateCalleeAccount
derive_inv_for (Tr T) tr updateCallerAccount
derive_inv_for (Tr T) tr updateCallerRegion
end Calls

/-! The loader and the vote program, except where the loader invokes. -/

section
open Svm.Native

/-- The trace is `T`. -/
def TrN (T : Array TraceEntry) : Native.St → Prop := fun s => s.txn.trace = T

variable (T : Array TraceEntry)

theorem upd_tr {f : TxnCtx → Except InstrError TxnCtx} (h : ∀ t t', f t = .ok t' → t'.trace = t.trace) :
    Inv (TrN T) (Native.upd f) := by
  refine ⟨fun s hs => ?_⟩
  change TrN T ((match f s.txn with
    | .ok t => modify fun s => { s with txn := t }
    | .error e => Native.fail e : Native.M Unit).run.run s).2
  cases e : f s.txn with
  | ok t => exact (h _ _ e).trans hs
  | error _ => exact hs

@[inv] theorem upd_setLamports_tr (instr : InstrInfo) (i l : Nat) : Inv (TrN T) (Native.upd (·.setLamports instr i l)) :=
  upd_tr T fun _ _ => setLamports_trace
@[inv] theorem upd_setOwner_tr (instr : InstrInfo) (i : Nat) (o : Pubkey) : Inv (TrN T) (Native.upd (·.setOwner instr i o)) :=
  upd_tr T fun _ _ => setOwner_trace
@[inv] theorem upd_setDataLength_tr (instr : InstrInfo) (i n : Nat) : Inv (TrN T) (Native.upd (·.setDataLength instr i n)) :=
  upd_tr T fun _ _ => setDataLength_trace
@[inv] theorem upd_setDataFromSlice_tr (instr : InstrInfo) (i : Nat) (d : ByteArray) :
    Inv (TrN T) (Native.upd (·.setDataFromSlice instr i d)) := upd_tr T fun _ _ => setDataFromSlice_trace
@[inv] theorem upd_writeDataAt_tr (instr : InstrInfo) (i o : Nat) (d : ByteArray) :
    Inv (TrN T) (Native.upd (·.writeDataAt instr i o d)) := upd_tr T fun _ _ => writeDataAt_trace
@[inv] theorem upd_setExecutable_tr (instr : InstrInfo) (i : Nat) (m : Nat → Nat) (b : Bool) :
    Inv (TrN T) (Native.upd (·.setExecutable instr i m b)) := upd_tr T fun _ _ => setExecutable_trace

@[inv] theorem modify_setDataLength_tr {s : Native.St} {instr : InstrInfo} {i n : Nat} {t : TxnCtx}
    (he : s.txn.setDataLength instr i n = .ok t) (hs : TrN T s) :
    Inv (TrN T) (modify fun st : Native.St => { st with txn := t } : Native.M PUnit) :=
  Inv.modify fun _ _ => (setDataLength_trace he).trans hs

derive_inv_for (TrN T) tr Native.gap
derive_inv_for (TrN T) tr Native.liftE
derive_inv_for (TrN T) tr Native.charge
derive_inv_for (TrN T) tr Native.keyAt
derive_inv_for (TrN T) tr Native.acctAt
derive_inv_for (TrN T) tr Native.requireAccts
end

namespace Loader
open Svm.LoaderV3
variable (T : Array TraceEntry)
derive_inv_for (TrN T) tr LoaderV3.requireSigner
derive_inv_for (TrN T) tr LoaderV3.requireDistinct
derive_inv_for (TrN T) tr LoaderV3.writeData
derive_inv_for (TrN T) tr LoaderV3.stateOf
derive_inv_for (TrN T) tr LoaderV3.requireDataMut
derive_inv_for (TrN T) tr LoaderV3.setState
derive_inv_for (TrN T) tr LoaderV3.setLamports
derive_inv_for (TrN T) tr LoaderV3.checkedAddLamports
derive_inv_for (TrN T) tr LoaderV3.setDataLength
derive_inv_for (TrN T) tr LoaderV3.requireSysvarAccount
derive_inv_for (TrN T) tr LoaderV3.rentOf
derive_inv_for (TrN T) tr LoaderV3.clockSlot
derive_inv_for (TrN T) tr LoaderV3.setExecutable
derive_inv_for (TrN T) tr LoaderV3.deployProgram
derive_inv_for (TrN T) tr LoaderV3.checkBuffer
derive_inv_for (TrN T) tr LoaderV3.initializeBuffer
derive_inv_for (TrN T) tr LoaderV3.write
derive_inv_for (TrN T) tr LoaderV3.upgrade
derive_inv_for (TrN T) tr LoaderV3.setAuthority
derive_inv_for (TrN T) tr LoaderV3.setAuthorityChecked
derive_inv_for (TrN T) tr LoaderV3.closeAccount
derive_inv_for (TrN T) tr LoaderV3.close
end Loader

namespace Votes
open Svm.Vote
variable (T : Array TraceEntry)
derive_inv_for (TrN T) tr Vote.requireSysvarAcct
derive_inv_for (TrN T) tr Vote.sysvar
derive_inv_for (TrN T) tr Vote.signers
derive_inv_for (TrN T) tr Vote.requireSigned
derive_inv_for (TrN T) tr Vote.loadState
derive_inv_for (TrN T) tr Vote.storeState
derive_inv_for (TrN T) tr Vote.authorize
derive_inv_for (TrN T) tr Vote.authorizeWithSeed
derive_inv_for (TrN T) tr Vote.requireSignerAcct
derive_inv_for (TrN T) tr Vote.beginVote
derive_inv_for (TrN T) tr Vote.updateTower
derive_inv_for (TrN T) tr Vote.withdraw
derive_inv_for (TrN T) tr Vote.process
end Votes

/-! The system program. -/

namespace Sysprog
open Svm.System

/-- The trace is `T`. -/
def Tr (T : Array TraceEntry) : TxnCtx × InstrInfo → Prop := fun s => s.1.trace = T

variable (T : Array TraceEntry)

theorem lift_tr {f : TxnCtx → InstrInfo → Except InstrError TxnCtx} (h : ∀ t i t', f t i = .ok t' → t'.trace = t.trace) :
    Inv (Tr T) (lift f) := by
  refine ⟨fun s hs => ?_⟩
  change Tr T ((match f s.1 s.2 with | .ok t => setTxn t | .error e => throw e : System.M Unit).run.run s).2
  cases e : f s.1 s.2 with
  | ok t => exact (h _ _ _ e).trans hs
  | error _ => exact hs

@[inv] theorem lift_setLamports_tr (i l : Nat) : Inv (Tr T) (lift fun t ins => t.setLamports ins i l) :=
  lift_tr T fun _ _ _ => setLamports_trace
@[inv] theorem lift_setOwner_tr (i : Nat) (o : Pubkey) : Inv (Tr T) (lift fun t ins => t.setOwner ins i o) :=
  lift_tr T fun _ _ _ => setOwner_trace
@[inv] theorem lift_setDataLength_tr (i n : Nat) : Inv (Tr T) (lift fun t ins => t.setDataLength ins i n) :=
  lift_tr T fun _ _ _ => setDataLength_trace
@[inv] theorem lift_writeDataAt_tr (i o : Nat) (d : ByteArray) : Inv (Tr T) (lift fun t ins => t.writeDataAt ins i o d) :=
  lift_tr T fun _ _ _ => writeDataAt_trace

derive_inv_for (Tr T) tr System.txn
derive_inv_for (Tr T) tr System.instr
derive_inv_for (Tr T) tr System.custom
derive_inv_for (Tr T) tr System.keyAt
derive_inv_for (Tr T) tr System.acctAt
derive_inv_for (Tr T) tr System.requireAccts
derive_inv_for (Tr T) tr System.isSigner
derive_inv_for (Tr T) tr System.anySigned
derive_inv_for (Tr T) tr System.setLamports
derive_inv_for (Tr T) tr System.checkedAdd
derive_inv_for (Tr T) tr System.checkedSub
derive_inv_for (Tr T) tr System.createWithSeed
derive_inv_for (Tr T) tr System.verifySeedAddress
derive_inv_for (Tr T) tr System.transferVerified
derive_inv_for (Tr T) tr System.transfer
derive_inv_for (Tr T) tr System.allocate
derive_inv_for (Tr T) tr System.assign
derive_inv_for (Tr T) tr System.allocateAndAssign
derive_inv_for (Tr T) tr System.createAccount
derive_inv_for (Tr T) tr System.requireKey
derive_inv_for (Tr T) tr System.requireRecentBlockhashes
derive_inv_for (Tr T) tr System.requireRent
derive_inv_for (Tr T) tr System.decodeNonce
derive_inv_for (Tr T) tr System.setNonceState
derive_inv_for (Tr T) tr System.withdrawNonce
derive_inv_for (Tr T) tr System.authorizeNonce
derive_inv_for (Tr T) tr System.upgradeNonce
derive_inv_for (Tr T) tr System.advanceNonce
derive_inv_for (Tr T) tr System.initializeNonce
derive_inv_for (Tr T) tr System.execute
end Sysprog

/-! Writing a program's output back, and the proof program. -/

section
open Svm.Deserialize

/-- The trace is `T`. -/
def TrT (T : Array TraceEntry) : TxnCtx → Prop := fun t => t.trace = T

variable (T : Array TraceEntry)

theorem out_tr {f : TxnCtx → Except InstrError TxnCtx} (h : ∀ t t', f t = .ok t' → t'.trace = t.trace) :
    Inv (TrT T) (Deserialize.upd f) := by
  unfold Deserialize.upd
  apply Inv.bind_get
  intro s hs
  split
  · exact Inv.set ((h _ _ (by assumption)).trans hs)
  · exact Inv.throw _

@[inv] theorem out_setLamports_tr (instr : InstrInfo) (i l : Nat) : Inv (TrT T) (Deserialize.upd (·.setLamports instr i l)) :=
  out_tr T fun _ _ => setLamports_trace
@[inv] theorem out_setOwner_tr (instr : InstrInfo) (i : Nat) (o : Pubkey) : Inv (TrT T) (Deserialize.upd (·.setOwner instr i o)) :=
  out_tr T fun _ _ => setOwner_trace
@[inv] theorem out_setDataLength_tr (instr : InstrInfo) (i n : Nat) :
    Inv (TrT T) (Deserialize.upd (·.setDataLength instr i n)) := out_tr T fun _ _ => setDataLength_trace
@[inv] theorem out_setDataFromSlice_tr (instr : InstrInfo) (i : Nat) (d : ByteArray) :
    Inv (TrT T) (Deserialize.upd (·.setDataFromSlice instr i d)) := out_tr T fun _ _ => setDataFromSlice_trace

derive_inv_for (TrT T) tr Deserialize.acctOf
derive_inv_for (TrT T) tr Deserialize.abiV1
derive_inv_for (TrT T) tr Deserialize.abiV0

theorem deserialize_trace (cfg : SerializeCfg) (t : TxnCtx) (instr : InstrInfo) (dep : Bool) (lens : Array Nat) (buf : ByteArray) :
    (deserializeParameters cfg t instr dep lens buf).2.trace = t.trace := by
  unfold deserializeParameters
  split
  · exact (Deserialize_abiV0_tr t.trace cfg instr lens buf).keep t rfl
  · exact (Deserialize_abiV1_tr t.trace cfg instr lens buf).keep t rfl

theorem proof_trace (f : FeatureSet) (t : TxnCtx) (ix : InstrInfo) (cu : Nat) : (ZkElGamal.execute f t ix cu).txn.trace = t.trace := by
  have all (cu : Nat) (writes : List ZkElGamal.Write) (t : TxnCtx) : (ZkElGamal.writeAll ix cu t writes).txn.trace = t.trace := by
    induction writes generalizing t with
    | nil => rfl
    | cons w rest ih =>
      unfold ZkElGamal.writeAll
      split
      · rfl
      · rename_i next applied
        refine (ih next).trans ?_
        cases w with
        | lamports => exact setLamports_trace applied
        | data => exact setDataFromSlice_trace applied
        | truncate => exact setDataLength_trace applied
        | owner => exact setOwner_trace applied
  unfold ZkElGamal.execute
  simp only [Id.run, pure]
  repeat' split
  all_goals first | rfl | exact all _ _ t

end

/-! ## What a run keeps -/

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

end

/-- A program that the record has an instruction of. -/
def Ran (K : Array Pubkey) (trace : Array TraceEntry) (program : Pubkey) : Prop :=
  ∃ e ∈ trace, K[e.instr.programIdx]? = some program

/-- A program that the record has an instruction of derives `x` from seeds. -/
def Derives (K : Array Pubkey) (trace : Array TraceEntry) (x : Pubkey) : Prop :=
  ∃ program, Ran K trace program ∧ ∃ seeds bump, derivePda program.bytes seeds bump = some x.bytes

/-- An instruction of the record marks `k` as a signer, or has a base key's signature for it. -/
def Touched (K : Array Pubkey) (trace : Array TraceEntry) (k : Pubkey) : Prop :=
  ∃ e ∈ trace, Marks K e.instr k ∨ SeedCall K e.instr k

/-- The record explains every signer that it has, by the transaction's own signers `S` or by a program that ran, and it has
the instructions of the stack `fs`. -/
structure Log (K : Array Pubkey) (S : Pubkey → Prop) (fs : List InstrFrame) (trace : Array TraceEntry) : Prop where
  known : ∀ e ∈ trace, ∀ x, Marks K e.instr x → S x ∨ Derives K trace x
  stack : ∀ f ∈ fs, ∃ e ∈ trace, e.instr = f.instr

/-- What a run keeps: the wallet is whole, or the record shows a signature for it. -/
structure Keep (K : Array Pubkey) (S : Pubkey → Prop) (i : Nat) (w : Account) (k : Pubkey) (fs : List InstrFrame)
    (t : TxnCtx) : Prop where
  pinned : Framed (PinnedSystem K) fs t
  log : Log K S fs t.trace
  whole : Whole i w t ∨ Touched K t.trace k

/-- An invoker keeps `Keep` for an instruction that is in the record. -/
def Invokes (K : Array Pubkey) (S : Pubkey → Prop) (i : Nat) (w : Account) (k : Pubkey) (fs : List InstrFrame)
    (invoke : Invoker) : Prop :=
  ∀ t instr cu, (∃ e ∈ t.trace, e.instr = instr) → Keep K S i w k fs t → Keep K S i w k fs (invoke t instr cu).txn

theorem Derives.mono {T T' : Array TraceEntry} {x : Pubkey} (h : Derives K T x) (sub : ∀ e ∈ T, e ∈ T') : Derives K T' x := by
  obtain ⟨p, ⟨e, he, hp⟩, rest⟩ := h
  exact ⟨p, ⟨e, sub e he, hp⟩, rest⟩

theorem Touched.mono {T T' : Array TraceEntry} {k : Pubkey} (h : Touched K T k) (sub : ∀ e ∈ T, e ∈ T') : Touched K T' k := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, sub e he, h⟩

section
variable {i : Nat} {w : Account} {k : Pubkey} {fs : List InstrFrame} {t t' : TxnCtx}

/-- What does not start an instruction, and keeps the wallet. -/
theorem Keep.same (h : Keep K S i w k fs t) (pinned : Framed (PinnedSystem K) fs t → Framed (PinnedSystem K) fs t')
    (held : Framed (Held K i w) fs t → Framed (Held K i w) fs t') (trace : t'.trace = t.trace) : Keep K S i w k fs t' where
  pinned := pinned h.pinned
  log := trace ▸ h.log
  whole := h.whole.elim (fun wh => .inl (held ⟨⟨h.pinned.1, wh⟩, h.pinned.2⟩).1.2) fun x => .inr (trace ▸ x)

theorem Keep.of {T : Array TraceEntry} (trace : t'.trace = T) (pinned : Framed (PinnedSystem K) fs t') (log : Log K S fs T)
    (whole : Whole i w t' ∨ Touched K T k) : Keep K S i w k fs t' := by
  subst trace
  exact ⟨pinned, log, whole⟩

/-- A new instruction in the record. -/
theorem Keep.push (h : Keep K S i w k fs t) (e : TraceEntry)
    (known : ∀ x, Marks K e.instr x → S x ∨ Derives K t.trace x) : Keep K S i w k fs { t with trace := t.trace.push e } := by
  have sub : ∀ e' ∈ t.trace, e' ∈ t.trace.push e := fun _ h => Array.mem_push.mpr (.inl h)
  refine ⟨⟨⟨h.pinned.1.keys, h.pinned.1.native⟩, h.pinned.2⟩, ⟨fun e' he x mx => ?_, fun f hf => ?_⟩, ?_⟩
  · rcases Array.mem_push.mp he with he | rfl
    · exact (h.log.known e' he x mx).imp_right (·.mono sub)
    · exact (known x mx).imp_right (·.mono sub)
  · obtain ⟨e', he, eq⟩ := h.log.stack f hf
    exact ⟨e', sub e' he, eq⟩
  · exact h.whole.imp id (·.mono sub)

/-- Where the signers of an instruction that `caller` invokes come from. -/
def Passed (K : Array Pubkey) (caller callee : InstrInfo) : Prop :=
  ∀ x, Marks K callee x → Marks K caller x ∨
    ∃ program, K[caller.programIdx]? = some program ∧ ∃ seeds bump, derivePda program.bytes seeds bump = some x.bytes

theorem Keep.passed {f : InstrFrame} (h : Keep K S i w k (f :: fs) t) {callee : InstrInfo} (p : Passed K f.instr callee) :
    ∀ x, Marks K callee x → S x ∨ Derives K t.trace x := by
  intro x mx
  obtain ⟨e, he, eq⟩ := h.log.stack f List.mem_cons_self
  rcases p x mx with m | ⟨program, hp, seeds⟩
  · exact h.log.known e he x (eq ▸ m)
  · exact .inr ⟨program, ⟨e, he, eq ▸ hp⟩, seeds⟩

end

/-- An invoked instruction has no signer but its caller's and the addresses that the caller's program derives. -/
theorem prepared_passed {t : TxnCtx} {caller callee : InstrInfo} {ci : CpiInstr} {signers : Array ByteArray}
    (keys : t.keys = K) {program : Pubkey} (named : t.programKey? caller = some program)
    (derived : ∀ b ∈ signers, ∃ seeds bump, derivePda program.bytes seeds bump = some b)
    (h : prepareInstruction t caller ci signers = .ok callee) : Passed K caller callee := by
  rintro x ⟨a, ha, signs, hx⟩
  obtain ⟨found, _, signer⟩ := prepareInstruction_no_escalation h a (by simpa using ha)
  rcases signer signs with hs | hs
  · obtain ⟨lt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    refine .inl ⟨_, Array.getElem_mem lt, by simpa [TxnCtx.isSignerIdx, lt] using hs, ?_⟩
    rw [show caller.accounts[a.indexInCaller].indexInTxn = a.indexInTxn by simpa using hp]
    exact hx
  · rw [keys, hx] at hs
    exact .inr ⟨program, by rw [← keys]; exact named, derived _ (by simpa using hs)⟩

/-- What the code of a program knows that is not the system program: `f` is on top of the stack, and the stores that the
account rules let it make keep the wallet. -/
structure Other (K : Array Pubkey) (i : Nat) (w : Account) (f : InstrFrame) (fs : List InstrFrame) : Prop where
  pinned : CtxInv (fun _ _ _ => True) (Framed (PinnedSystem K) (f :: fs))
  held : CtxInv (fun _ _ _ => True) (Framed (Held K i w) (f :: fs))
  top : Running (Framed (PinnedSystem K) (f :: fs)) f.instr
  topHeld : Running (Framed (Held K i w) (f :: fs)) f.instr

/-- An `Inv` goal by the shape of the program, as `inv_auto` does it, with a term for the steps that start no instruction. -/
local macro "steps" "(" leaf:term ")" "[" ts:term,* "]" : tactic => do
  let user ← ts.getElems.mapM fun t => `(tactic| (with_reducible refine $t))
  `(tactic| repeat' first
    | intro _
    | inv_let
    | exact $leaf
    $[| $user:tactic]*
    | with_reducible apply Inv.bind_get
    | with_reducible apply Inv.bind
    | with_reducible apply Inv.map
    | with_reducible apply Inv.ite
    | with_reducible apply Inv.forIn_range
    | with_reducible apply Inv.forIn_list
    | with_reducible apply Inv.forIn_array
    | with_reducible exact Inv.pure _
    | with_reducible exact Inv.throw _
    | with_reducible exact Inv.get
    | inv_hyp
    | with_reducible apply Inv.set
    | split
    | dsimp -zeta only)

/-! ## The invoke syscalls -/

namespace Calls
open Svm.Sys
variable {r : Array RegionDesc} {i : Nat} {w : Account} {k : Pubkey} {f : InstrFrame} {fs : List InstrFrame}

/-- `Keep`, with the region table and the instruction as they were. -/
def KeepS (K : Array Pubkey) (S : Pubkey → Prop) (i : Nat) (w : Account) (k : Pubkey) (f : InstrFrame) (fs : List InstrFrame)
    (r : Array RegionDesc) (s : SysState) : Prop := Keep K S i w k (f :: fs) s.ctx.txn ∧ FixedCtx r f.instr s

theorem leaf {α : Type} {m : SysM α} (h1 : Inv (SyscallInv (Framed (PinnedSystem K) (f :: fs)) r f.instr) m)
    (h2 : Inv (SyscallInv (Framed (Held K i w) (f :: fs)) r f.instr) m) (h3 : ∀ T, Inv (Tr T) m) :
    Inv (KeepS K S i w k f fs r) m := by
  refine ⟨fun s hs => ⟨?_, (h1.keep s ⟨hs.1.pinned, hs.2⟩).2⟩⟩
  exact hs.1.same (fun p => (h1.keep s ⟨p, hs.2⟩).1) (fun p => (h2.keep s ⟨p, hs.2⟩).1) ((h3 s.ctx.txn.trace).keep s rfl)

theorem bind_ctx {β : Type} {g : InvokeCtx → SysM β}
    (h : ∀ c, Keep K S i w k (f :: fs) c.txn → c.instr = f.instr → Inv (KeepS K S i w k f fs r) (g c)) :
    Inv (KeepS K S i w k f fs r) (getCtx >>= g) := by
  unfold getCtx
  simp only [bind_assoc, pure_bind]
  exact Inv.bind_get fun s hs => h s.ctx hs.1 hs.2.2

/-- A step of a syscall that starts no instruction. -/
local macro "plain" o:term:max : term => `(leaf
  (Inv.and (have := Other.pinned $o; have := Other.top $o; by inv_leaf) (by inv_leaf))
  (Inv.and (have := Other.held $o; have := Other.topHeld $o; by inv_leaf) (by inv_leaf)) (fun _ => by inv_leaf))

theorem callee_leaf (o : Other K i w f fs) (ca : CallerAccount) :
    Inv (KeepS K S i w k f fs r) (updateCalleeAccount ca) :=
  leaf (updateCalleeAccount_J o.pinned o.top ca) (updateCalleeAccount_J o.held o.topHeld ca) fun _ => by inv_leaf

theorem translateSigners_ret {I : SysState → Prop} (descs : ∀ v c m, Inv I (readSliceDescs v c m))
    (bytes : ∀ d, Inv I (readDescBytes d)) (program : Pubkey) (va cnt : Nat) :
    Ret I (translateSigners va cnt program)
      (fun signers => ∀ b ∈ signers, ∃ seeds bump, derivePda program.bytes seeds bump = some b) := by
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
  · exact Ret.throw_bind
  · split
    · rename_i addr found
      refine Ret.pure ?_
      intro b hb
      rcases Array.mem_push.mp hb with hb | rfl
      · exact known b hb
      · exact ⟨seeds, none, found⟩
    · exact Ret.throw_bind

open Lean Elab Tactic Meta in
/-- Substitute the outermost `let` of the program of the goal, and no other. -/
local elab "zeta_head" : tactic => withMainContext do
  let g ← getMainGoal
  let .app f m := (← instantiateMVars (← g.getType)).consumeMData | throwError "not a program"
  let .letE _ _ v b _ := m.consumeMData.headBeta | throwError "no `let`"
  replaceMainGoal [← g.replaceTargetDefEq (.app f (b.instantiate1 v))]

attribute [-inv] updateCalleeAccount_J

theorem invokeSignedCore_keeps (o : Other K i w f fs) {invoke : Invoker} (hinv : Invokes K S i w k (f :: fs) invoke)
    (abi : CpiAbi) (instrVa infosVa infoCnt seedsVa seedsCnt : Nat) :
    Inv (KeepS K S i w k f fs r) (invokeSignedCore abi invoke instrVa infosVa infoCnt seedsVa seedsCnt) := by
  have fails {α β : Type} {e : SyscallErr} {g : α → SysM β} : Inv (KeepS K S i w k f fs r) ((fail e : SysM α) >>= g) :=
    (Ret.throw_bind (R := fun _ => True)).inv
  unfold invokeSignedCore
  refine Inv.bind (plain o) fun _ => Inv.bind (plain o) fun ci => bind_ctx fun ctx hc hi => ?_
  split
  · rename_i program named
    refine (translateSigners_ret (fun _ _ _ => plain o) (fun _ => plain o) program _ _).bind_inv fun signers derived => ?_
    have callee : ∀ callee, prepareInstruction ctx.txn ctx.instr ci signers = .ok callee → Passed K f.instr callee :=
      fun callee h => hi ▸ prepared_passed hc.pinned.1.keys named derived h
    inv_let
    · intro _
      zeta_head
      split
      · rename_i c made
        refine (Ret.pure (Q := Passed K f.instr) (callee c made)).bind_inv fun c passed => ?_
        steps (plain o) [callee_leaf o _, bind_ctx fun _ _ _ => ?_]
        rename_i s hs
        exact ⟨hinv _ _ _ ⟨_, Array.mem_push_self, rfl⟩ (hs.1.push _ (hs.1.passed passed)), hs.2⟩
      · exact fails
    · intro go rest
      split
      · exact fails
      · exact rest _
  · exact Inv.throw _

theorem invokeSigned_keeps (o : Other K i w f fs) {invoke : Invoker} (hinv : Invokes K S i w k (f :: fs) invoke)
    (abi : CpiAbi) (instrVa infosVa infoCnt seedsVa seedsCnt : Nat) :
    Inv (KeepS K S i w k f fs r) (invokeSigned abi invoke instrVa infosVa infoCnt seedsVa seedsCnt) := by
  unfold invokeSigned
  have sync : ∀ toMemory : Bool, Inv (KeepS K S i w k f fs r) ((modify fun s : SysState =>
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
    split
    · exact hs
    · refine ⟨hs.1.same ?_ ?_ (pullAccounts_trace _ _ _ _), hs.2⟩
      · exact pullAccounts_keep o.pinned _ _ _ (hs.2.2 ▸ o.top)
      · exact pullAccounts_keep o.held _ _ _ (hs.2.2 ▸ o.topHeld)
  have core := invokeSignedCore_keeps (r := r) o hinv abi instrVa infosVa infoCnt seedsVa seedsCnt
  steps (core) [sync _, Inv.tryCatch ?_ fun _ => ?_]

/-- Every syscall keeps `Keep`, when an invoked instruction does. -/
theorem table_keeps (o : Other K i w f fs) {invoke : Invoker} (hinv : Invokes K S i w k (f :: fs) invoke) :
    ∀ p ∈ table invoke, ∀ a b c d e, Inv (KeepS K S i w k f fs r) (p.2 a b c d e) := by
  intro p hp a b c d e
  by_cases calls : p.1 = "sol_invoke_signed_c" ∨ p.1 = "sol_invoke_signed_rust"
  · simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hp
    repeat' rcases hp with hp | hp
    all_goals first
      | exact invokeSigned_keeps o hinv _ _ _ _ _ _
      | exact absurd calls (by decide)
  · -- The others do not use the invoker.
    let still : Invoker := fun t _ cu => ⟨t, cu, .ok ()⟩
    have mem : p ∈ table still := by
      simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      repeat' rcases hp with hp | hp
      all_goals first
        | (simp only [true_or, or_true]; done)
        | exact absurd (by first | exact .inl rfl | exact .inr rfl) calls
    refine leaf (table_inv (invoke := still) o.pinned o.top (fun _ _ _ h => h) p mem a b c d e)
      (table_inv (invoke := still) o.held o.topHeld (fun _ _ _ h => h) p mem a b c d e) fun T => ?_
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hp
    repeat' rcases hp with hp | hp
    all_goals first
      | exact absurd (by first | exact .inl rfl | exact .inr rfl) calls
      | inv_leaf

end Calls

/-! ## Running a program -/

section
variable {i : Nat} {w : Account} {k : Pubkey} {f : InstrFrame} {fs : List InstrFrame}

theorem syscallHandler_keeps (o : Other K i w f fs) {invoke : Invoker} (hinv : Invokes K S i w k (f :: fs) invoke)
    {r : Array RegionDesc} (features : FeatureSet) (memCfg : MemCfg) (key : U32) (s : VmState) (ctx : InvokeCtx)
    (h : InvokeInv (Keep K S i w k (f :: fs)) r f.instr ctx) :
    InvokeInv (Keep K S i w k (f :: fs)) r f.instr (syscallHandler features memCfg invoke key s ctx).env := by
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
      exact (Calls.table_keeps (r := r) o hinv (name, sc) hmem ((s.getReg 1).toNat) ((s.getReg 2).toNat) ((s.getReg 3).toNat)
        ((s.getReg 4).toNat) ((s.getReg 5).toNat)).keep { vm := s, ctx, memCfg } h

theorem bpfExecute_keeps (o : Other K i w f fs) {invoke : Invoker} (hinv : Invokes K S i w k (f :: fs) invoke)
    (env : ExecEnv) (t : TxnCtx) (cu : Nat) (rp : ReadyProgram) (isDeprecated : Bool) (h : Keep K S i w k (f :: fs) t) :
    Keep K S i w k (f :: fs) (bpfExecute invoke env t f.instr cu rp isDeprecated).txn := by
  unfold bpfExecute
  simp only [bpfReturn, Id.run, bind, pure]
  split
  · rename_i sr _
    have hk : ∀ (s : VmState) (ctx : InvokeCtx), ctx.txn = t → ctx.instr = f.instr →
        Keep K S i w k (f :: fs) (run rp.program (syscallHandler env.features rp.program.memCfg invoke) s ctx).env.txn := by
      intro s ctx htxn hinstr
      unfold run
      exact (runFuel_env (Q := InvokeInv (Keep K S i w k (f :: fs)) ctx.regions f.instr) rp.program _
        (fun key s env' hq => syscallHandler_keeps o hinv _ _ key s env' hq) _ s ctx ⟨htxn ▸ h, rfl, hinstr⟩).1
    have pull {t : TxnCtx} (regions : Array RegionDesc) (mem : Memory) (h : Keep K S i w k (f :: fs) t) :
        Keep K S i w k (f :: fs) (pullAccounts regions f.instr t mem) :=
      h.same (pullAccounts_keep o.pinned _ _ _ o.top) (pullAccounts_keep o.held _ _ _ o.topHeld) (pullAccounts_trace _ _ _ _)
    have back {t : TxnCtx} (cfg : SerializeCfg) (dep : Bool) (lens : Array Nat) (buf : ByteArray)
        (h : Keep K S i w k (f :: fs) t) : Keep K S i w k (f :: fs) (deserializeParameters cfg t f.instr dep lens buf).2 :=
      h.same (deserializeParameters_keep o.pinned _ _ o.top _ _ _) (deserializeParameters_keep o.held _ _ o.topHeld _ _ _)
        (deserialize_trace _ _ _ _ _ _)
    repeat' split
    all_goals first
      | exact h
      | exact pull _ _ (hk _ _ rfl rfl)
      | exact back _ _ _ _ (pull _ _ (hk _ _ rfl rfl))
  · exact h

end

/-! ## The upgradeable loader -/

namespace Loader
open Svm.LoaderV3
variable {instr : InstrInfo} {i : Nat} {w : Account} {k : Pubkey} {f : InstrFrame} {fs : List InstrFrame}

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

attribute [-inv] rentOf_inv clockSlot_inv setExecutable_inv deployProgram_inv upgrade_inv setAuthority_inv close_inv
attribute [inv] rentOf_keeps clockSlot_keeps setExecutable_keeps deployProgram_keeps upgrade_keeps setAuthority_keeps close_keeps

/-- `Keep`, in the loader's state. -/
def KeepN (K : Array Pubkey) (S : Pubkey → Prop) (i : Nat) (w : Account) (k : Pubkey) (fs : List InstrFrame)
    (s : Native.St) : Prop := Keep K S i w k fs s.txn

theorem leaf {α : Type} {m : Native.M α} (h1 : Keeps (Framed (PinnedSystem K) fs) m) (h2 : Keeps (Framed (Held K i w) fs) m)
    (h3 : ∀ T, Inv (TrN T) m) : Inv (KeepN K S i w k fs) m :=
  ⟨fun s hs => Keep.same hs (h1.keep s) (h2.keep s) ((h3 s.txn.trace).keep s rfl)⟩

theorem invokeSystem_keeps (env : Env) (hinv : Invokes K S i w k (f :: fs) env.invoke) (data : ByteArray)
    (metas : Array CpiMeta) (signers : Array ByteArray)
    (derived : ∀ program, K[f.instr.programIdx]? = some program →
      ∀ b ∈ signers, ∃ seeds bump, derivePda program.bytes seeds bump = some b)
    (named : ∃ program, K[f.instr.programIdx]? = some program) :
    Inv (KeepN K S i w k (f :: fs)) (invokeSystem f.instr env data metas signers) := by
  obtain ⟨program, named⟩ := named
  unfold invokeSystem
  apply Inv.bind_get
  intro s hs
  dsimp only
  split
  · exact Inv.throw _
  · rename_i callee made
    have keys := hs.pinned.1.keys
    have passed : Passed K f.instr callee :=
      prepared_passed keys (by unfold TxnCtx.programKey?; rw [keys]; exact named) (derived program named) made
    refine Inv.bind (Inv.set (hinv _ _ _ ⟨_, Array.mem_push_self, rfl⟩ (Keep.push hs _ (Keep.passed hs passed)))) fun _ => ?_
    split
    · exact Inv.throw _
    · exact Inv.pure _

theorem programDataAddress_derived {loader program : Pubkey} {derived : ByteArray}
    (h : programDataAddress loader program = some derived) :
    ∀ b ∈ #[derived], ∃ seeds bump, derivePda loader.bytes seeds bump = some b := by
  intro b hb
  obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some h
  simp only [List.mem_toArray, List.mem_singleton] at hb
  exact ⟨_, _, hb ▸ hn⟩

/-- A step of the loader that starts no instruction. -/
local macro "plain" o:term:max : term => `(leaf (have := Other.pinned $o; have := Other.top $o; by inv_leaf)
  (have := Other.held $o; have := Other.topHeld $o; by inv_leaf) (fun _ => by inv_leaf))

set_option maxHeartbeats 800000 in
theorem deploy_keeps (o : Other K i w f fs) (env : Env) (hinv : Invokes K S i w k (f :: fs) env.invoke) {loader : Pubkey}
    (named : K[f.instr.programIdx]? = some loader) (n : Nat) :
    Inv (KeepN K S i w k (f :: fs)) (deployWithMaxDataLen f.instr env loader n) := by
  unfold deployWithMaxDataLen
  steps (plain o) [invokeSystem_keeps env hinv _ _ _ ?_ ⟨loader, named⟩]
  all_goals
    rename_i same _ _
    rw [named] at same
    cases same
    exact programDataAddress_derived (by with_reducible assumption) _ (by with_reducible assumption)

theorem extend_keeps (o : Other K i w f fs) (env : Env) (hinv : Invokes K S i w k (f :: fs) env.invoke) {loader : Pubkey}
    (named : K[f.instr.programIdx]? = some loader) (n : Nat) :
    Inv (KeepN K S i w k (f :: fs)) (extendProgram f.instr env loader n) := by
  unfold extendProgram
  steps (plain o) [invokeSystem_keeps env hinv _ _ _ ?_ ⟨loader, named⟩]
  all_goals exact absurd ‹_ ∈ #[]› (Array.not_mem_empty _)

theorem named_of {s : Native.St} {loader : Pubkey} (h : KeepN K S i w k (f :: fs) s)
    (named : s.txn.programKey? f.instr = some loader) : K[f.instr.programIdx]? = some loader := by
  rw [← h.pinned.1.keys]
  exact named

theorem process_keeps (o : Other K i w f fs) (env : Env) (hinv : Invokes K S i w k (f :: fs) env.invoke) :
    Inv (KeepN K S i w k (f :: fs)) (process f.instr env) := by
  unfold process
  steps (plain o) [deploy_keeps o env hinv ?_ _, extend_keeps o env hinv ?_ _]
  all_goals exact named_of ‹KeepN K S i w k (f :: fs) _› (by with_reducible assumption)

theorem process_run (o : Other K i w f fs) (env : Env) (hinv : Invokes K S i w k (f :: fs) env.invoke) {t : TxnCtx} {cu : Nat}
    (h : Keep K S i w k (f :: fs) t) {res : Except (Halt InstrError) Unit} {s : Native.St}
    (e : (process f.instr env).run.run ⟨t, cu⟩ = (res, s)) : Keep K S i w k (f :: fs) s.txn :=
  (process_keeps o env hinv).keep_of_eq e h

end Loader

/-! ## One instruction, with all that it invokes -/

section
variable {i : Nat} {w : Account} {k : Pubkey}

theorem loaders_not_system : bpfLoaders.contains Pubkey.systemProgram = false := by decide

/-- Running the program that an instruction of the record names. -/
theorem dispatch_keeps (key : K[i]? = some k) (wallet : w.owner = Pubkey.systemProgram ∧ w.data.size = 0)
    (noLoader : Pubkey.nativeLoader ∉ K) (notSysvar : k ≠ Pubkey.sysvarInstructions) {f : InstrFrame} {fs : List InstrFrame}
    {invoke : Invoker} (hinv : Invokes K S i w k (f :: fs) invoke) (env : ExecEnv) (t : TxnCtx) (cu : Nat)
    (h : Keep K S i w k (f :: fs) t) : Keep K S i w k (f :: fs) (dispatch invoke env t f.instr cu).txn := by
  have h' : Keep K S i w k (f :: fs) { t with returnData := {} } :=
    h.same (fun p => ⟨⟨p.1.keys, p.1.native⟩, p.2⟩) (fun p => ⟨Held.frame (t := t) rfl rfl p.1, p.2⟩) rfl
  have pin := h.pinned.1
  have pins : CtxInv (fun _ _ _ => True) (Framed (PinnedSystem K) (f :: fs)) := (PinnedSystem.inv noLoader).framed _
  unfold dispatch
  simp only []
  split
  · rename_i name prog hkey hprog
    have named : K[f.instr.programIdx]? = some name := by rw [← pin.keys]; exact hkey
    split
    · exact h
    split
    · exact h
    rename_i c hc
    by_cases sys : name = Pubkey.systemProgram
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
        let s0 : TxnCtx × InstrInfo := ({ t with returnData := {} }, f.instr)
        have pinned := ((System.execute_inv ((PinnedSystem.inv (K := K) noLoader).framed (f :: fs)) (Framed.onTop f fs) senv rfl
          f.instr.data).keep s0 ⟨h'.pinned, rfl⟩).1
        have trace := (Sysprog.System_execute_tr t.trace senv f.instr.data).keep s0 rfl
        refine Keep.of trace pinned h.log ?_
        by_cases touched : Touched K t.trace k
        · exact .inr touched
        · -- The record has this instruction, and it neither marks the wallet nor has a base key's signature for it.
          have wh := h'.whole.resolve_right touched
          obtain ⟨e, he, eq⟩ := h.log.stack f List.mem_cons_self
          have u : Unsigned K (Marks K f.instr) i k w :=
            ⟨key, fun m => touched ⟨e, he, .inl (eq ▸ m)⟩, wallet.2, wallet.1⟩
          have own := (system_ret u (fun ia mem signs x hx => ⟨ia, mem, signs, hx⟩) senv fun base seed owner hs hb ha =>
            touched ⟨e, he, .inr (eq ▸ ⟨by rw [named, sys], base, seed, owner, hs, hb, ha⟩)⟩).out s0 ⟨pin.keys, rfl, wh⟩
          exact .inl own.1.2.2
    · -- Any other program does not own the wallet.
      have other : K[f.instr.programIdx]? ≠ some Pubkey.systemProgram := by
        rw [named]; exact fun e => sys (Option.some.inj e)
      have u : Unsigned K (fun _ => False) i k w := ⟨key, id, wallet.2, wallet.1⟩
      have o : Other K i w f fs := {
        pinned := pins
        held := held_ctx u noLoader notSysvar fs other
        top := ⟨Framed.onTop f fs, fun _ t h => by rw [running_frame h.1.keys h.2]; exact other⟩
        topHeld := ⟨Framed.onTop f fs, fun _ t h => by rw [running_frame h.1.1.keys h.2]; exact other⟩ }
      split
      · unfold bpfLoaderExecute
        simp only [Id.run, pure, executeImage]
        repeat' split
        all_goals first
          | exact h'
          | exact bpfExecute_keeps o hinv _ _ _ _ _ h'
          | exact Loader.process_run o { features := env.features, slot := env.slot, sysvars := env.sysvars, invoke } hinv h'
              (by assumption)
      · split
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
            · exact h'.same (fun p => (Vote.process_inv o.pinned f.instr _ o.top).keep ⟨_, cu⟩ p)
                (fun p => (Vote.process_inv o.held f.instr _ o.topHeld).keep ⟨_, cu⟩ p)
                ((Votes.Vote_process_tr t.trace f.instr _).keep ⟨_, cu⟩ rfl)
            · split
              · exact h'.same (ZkElGamal.execute_keeps o.pinned _ _ f.instr o.top cu)
                  (ZkElGamal.execute_keeps o.held _ _ f.instr o.topHeld cu) (proof_trace _ _ _ _)
              · exact h
  · exact h

/-- **An instruction of the record keeps the wallet, or the record shows a signature for it**, whatever it invokes. -/
theorem executeInstrN_keeps (key : K[i]? = some k) (wallet : w.owner = Pubkey.systemProgram ∧ w.data.size = 0)
    (noLoader : Pubkey.nativeLoader ∉ K) (notSysvar : k ≠ Pubkey.sysvarInstructions) (env : ExecEnv) :
    ∀ free fs, Invokes K S i w k fs (executeInstrN free env) := by
  intro free
  induction free with
  | zero =>
    intro fs t instr cu _ h
    unfold executeInstrN
    split <;> exact h
  | succ n ih =>
    intro fs t instr cu mem h
    unfold executeInstrN
    split
    · exact h
    · rename_i t1 hpush
      let f : InstrFrame := { instr, startLamports := t.instrLamports instr }
      have h1 : Keep K S i w k (f :: fs) t1 := by
        rw [TxnCtx.push_ok hpush]
        have p := TxnCtx.markCurrentInstr_keep
          ((PinnedSystem.inv (W := fun _ _ _ => True) noLoader).framed (f :: fs)) (t := { t with stack := f :: t.stack })
          t.currentIdx ⟨⟨h.pinned.1.keys, h.pinned.1.native⟩, by rw [h.pinned.2]⟩
        have same := markCurrentInstr_trace { t with stack := f :: t.stack } t.currentIdx
        refine Keep.of same p ⟨h.log.known, fun g hg => ?_⟩ ?_
        · rcases List.mem_cons.mp hg with rfl | hg
          · exact mem
          · exact h.log.stack g hg
        · refine h.whole.imp (fun ⟨l, hl, hacc⟩ => ⟨l, hl, ?_⟩) id
          rw [TxnCtx.markCurrentInstr_get_ne _ _ i ?_]
          · exact hacc
          · change t.keys[i]? ≠ _
            rw [h.pinned.1.keys, key]
            exact fun e => notSysvar (Option.some.inj e)
      have h2 := dispatch_keeps key wallet noLoader notSysvar (ih (f :: fs)) env t1 cu h1
      have h3 : Keep K S i w k fs (dispatch (executeInstrN n env) env t1 instr cu).txn.pop.1 := by
        change Keep K S i w k (f :: fs) (dispatch (executeInstrN n env) env t1 instr cu).txn at h2
        generalize (dispatch (executeInstrN n env) env t1 instr cu).txn = tt at h2
        unfold TxnCtx.pop
        rw [h2.pinned.2]
        exact ⟨⟨⟨h2.pinned.1.keys, h2.pinned.1.native⟩, rfl⟩,
          ⟨h2.log.known, fun g hg => h2.log.stack g (List.mem_cons_of_mem _ hg)⟩, h2.whole⟩
      simp only []
      split <;> exact h3

/-- The instructions of a transaction. -/
theorem runInstructions_keeps (key : K[i]? = some k) (wallet : w.owner = Pubkey.systemProgram ∧ w.data.size = 0)
    (noLoader : Pubkey.nativeLoader ∉ K) (notSysvar : k ≠ Pubkey.sysvarInstructions) (env : ExecEnv) (tx : Txn)
    (writable : Array Bool) (signers : ∀ ix x, Marks K (tx.instrInfo writable ix) x → S x) (fs : List InstrFrame) :
    ∀ (fuel : Nat) (t : TxnCtx) (cu j : Nat), Keep K S i w k fs t →
      Keep K S i w k fs (runInstructions env tx writable t cu j fuel).txn := by
  intro fuel
  induction fuel with
  | zero => intro t cu j h; unfold runInstructions; exact h
  | succ n ih =>
    intro t cu j h
    unfold runInstructions
    split
    · exact h
    · rename_i ix _
      have started : Keep K S i w k fs (t.beginTopLevel (tx.instrInfo writable ix) j) :=
        (h.push ⟨tx.instrInfo writable ix, 1⟩ fun x mx => .inl (signers ix x mx)).same
          (fun p => ⟨⟨p.1.keys, p.1.native⟩, p.2⟩)
          (fun p => ⟨Held.frame (t := { t with trace := t.trace.push ⟨tx.instrInfo writable ix, 1⟩ }) rfl rfl p.1, p.2⟩) rfl
      have ho : Keep K S i w k fs (executeTopLevel env t (tx.instrInfo writable ix) cu j).txn :=
        executeInstrN_keeps key wallet noLoader notSysvar env _ fs _ _ cu ⟨_, Array.mem_push_self, rfl⟩ started
      simp only []
      split
      · exact ho
      · exact ih _ _ _ ho

end

/-! ## A transaction -/

/-- `k` is one of the keys that the transaction is signed with: the first `numSignatures` of its message. -/
def Signer (tx : Txn) (k : Pubkey) : Prop := ∃ i < tx.numSignatures, tx.staticKeys[i]? = some k

/-- The record of the run: the instructions that the transaction started, top-level and invoked, in order. `o` is the
transaction's outcome, whose fee the run starts after. (Of a transaction that fails only the fee payer's account and the
nonce account are stored, so there the record does not matter.) -/
def record (b : SlotBank) (tx : Txn) (a : Admitted) (o : TxnOutcome) : Array TraceEntry :=
  (a.execution b.toBank tx o.feePayerLamports).txn.trace

/-- A program signed for `x` in the run: an instruction of the record marks `x` as a signer, and a program that the record has
an instruction of derives `x` from seeds. -/
def ProgramSigned (K : Array Pubkey) (trace : Array TraceEntry) (x : Pubkey) : Prop :=
  (∃ e ∈ trace, Marks K e.instr x) ∧ Derives K trace x

/-- A base key signed for `k` in the run: the record has an instruction for the system program whose own data has a base key,
a seed and an owner that make the address `k` (`seeds?`), and which marks that base key as a signer. The base key signed the
transaction, or a program signed for it. -/
def BaseSigned (tx : Txn) (K : Array Pubkey) (trace : Array TraceEntry) (k : Pubkey) : Prop :=
  ∃ e ∈ trace, K[e.instr.programIdx]? = some Pubkey.systemProgram ∧ ∃ base seed owner,
    seeds? K e.instr = some (base, seed, owner) ∧ System.addressWithSeed base seed owner = .ok k ∧
    Marks K e.instr base ∧ (Signer tx base ∨ ProgramSigned K trace base)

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
    (wallet : Wallet (b.get k)) (own : ¬Signer tx k) (program : ¬ProgramSigned a.keys (record b tx a o) k)
    (base : ¬BaseSigned tx a.keys (record b tx a o) k) :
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
    exact own (signer hk (decide_eq_true signed.1))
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
    have marked : ∀ ix x, Marks a.keys (tx.instrInfo a.writable ix) x → Signer tx x := by
      rintro ix x ⟨ia, hia, s, hx⟩
      exact signer hx (by rw [← tx.instrInfo_signer a.writable ix hia]; exact s)
    have start : Keep a.keys (Signer tx) i (b.get k) k [] (a.instructionContext tx o.feePayerLamports) := by
      refine ⟨⟨⟨rfl, fun j prog hj hp => ?_⟩, rfl⟩, ⟨fun e he => absurd he (Array.not_mem_empty e), fun f hf => absurd hf List.not_mem_nil⟩,
        .inl ⟨(b.get k).lamports, Nat.le_refl _, ?_⟩⟩
      · rw [Admitted.instructionContext_slot ha _ (i := j) (key := Pubkey.systemProgram) hj] at hp
        simp only [system_ne_sysvarInstructions, ite_false, Option.some.injEq] at hp
        rw [← hp]
        split <;> exact native
      · rw [Admitted.instructionContext_slot ha _ hk]
        simp only [sysvar, hi0, ite_false]
        rfl
    have done := runInstructions_keeps hk wallet noLoader sysvar
      (a.executionEnv b.toBank (a.instructionContext tx o.feePayerLamports).accounts) tx a.writable marked []
      tx.instrs.size _ a.budget.unitLimit 0 start
    change Keep a.keys (Signer tx) i (b.get k) k [] (a.execution b.toBank tx o.feePayerLamports).txn at done
    have explained : ∀ e ∈ record b tx a o, ∀ x, Marks a.keys e.instr x →
        Signer tx x ∨ ProgramSigned a.keys (record b tx a o) x := fun e he x mx =>
      (done.log.known e he x mx).imp_right fun d => ⟨⟨e, he, mx⟩, d⟩
    have untouched : ¬Touched a.keys (record b tx a o) k := by
      rintro ⟨e, he, m | ⟨sys, base', seed, owner, hs, mb, made⟩⟩
      · exact (explained e he k m).elim own program
      · exact base ⟨e, he, sys, base', seed, owner, hs, made, mb, explained e he base' mb⟩
    obtain ⟨l, hl, there⟩ := done.whole.resolve_right untouched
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

/-- **A wallet's lamports fall only when it signed.** Its key is one of those that the transaction is signed with (as the fee
payer's is), or a program signed for it in this run, or a base key did. The last two are about the instructions that the run
started, not about what seeds exist: with a free choice of seeds nearly every address has some. -/
theorem debit_signed {b next : SlotBank} {tx : Txn} {a : Admitted} {o : TxnOutcome} {k : Pubkey}
    (ha : admitTxn b.toBank tx = .ok a) (ran : executeTxn b.toBank tx = .ok o) (run : b.commit tx o = .ok next)
    (signed : WellSigned tx) (noLoader : Pubkey.nativeLoader ∉ a.keys)
    (native : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (wallet : Wallet (b.get k)) (less : (next.get k).lamports < (b.get k).lamports) :
    Signer tx k ∨ ProgramSigned a.keys (record b tx a o) k ∨ BaseSigned tx a.keys (record b tx a o) k := by
  apply Classical.byContradiction
  intro no
  simp only [not_or] at no
  exact Nat.not_le_of_lt less
    (wallet_kept ha ran run signed noLoader native wallet no.1 no.2.1 no.2.2).2

/-- **A wallet gets another owner, or data, only when it signed**, in the same sense. -/
theorem taken_signed {b next : SlotBank} {tx : Txn} {a : Admitted} {o : TxnOutcome} {k : Pubkey}
    (ha : admitTxn b.toBank tx = .ok a) (ran : executeTxn b.toBank tx = .ok o) (run : b.commit tx o = .ok next)
    (signed : WellSigned tx) (noLoader : Pubkey.nativeLoader ∉ a.keys)
    (native : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (wallet : Wallet (b.get k)) (taken : ¬Wallet (next.get k)) :
    Signer tx k ∨ ProgramSigned a.keys (record b tx a o) k ∨ BaseSigned tx a.keys (record b tx a o) k := by
  apply Classical.byContradiction
  intro no
  simp only [not_or] at no
  exact taken (wallet_kept ha ran run signed noLoader native wallet no.1 no.2.1 no.2.2).1

/-- No instruction that the run started for the system program is one of the four that name a base key and a seed. -/
def NoSeeds (K : Array Pubkey) (trace : Array TraceEntry) : Prop :=
  ∀ e ∈ trace, K[e.instr.programIdx]? = some Pubkey.systemProgram → seeds? K e.instr = none

theorem NoSeeds.not_base {tx : Txn} {K : Array Pubkey} {trace : Array TraceEntry} (h : NoSeeds K trace) (k : Pubkey) :
    ¬BaseSigned tx K trace k := by
  rintro ⟨e, he, sys, _, _, _, hs, _⟩
  rw [h e he sys] at hs
  cases hs

/-! ## A key pair's wallet -/

/-- No program derives a point of the curve, which every public key is. -/
theorem not_derived {K : Array Pubkey} {trace : Array TraceEntry} {k : Pubkey} (point : Crypto.Ed25519.isOnCurve k.bytes = true) :
    ¬ProgramSigned K trace k := by
  rintro ⟨_, program, _, seeds, bump, h⟩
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
the wallet lost lamports, the packet has a signature of its message that verifies under the wallet's key; or the run started
one of the system program's instructions with a seed whose base key, seed and owner hash to the wallet's address, and the base
key signed. -/
theorem debit_verified {raw : ByteArray} (v : Wire.VerifiedTxn raw) {b next : SlotBank} {a : Admitted} {o : TxnOutcome}
    {k : Pubkey} (ha : admitTxn b.toBank v.txn = .ok a) (ran : executeTxn b.toBank v.txn = .ok o)
    (run : b.commit v.txn o = .ok next) (noLoader : Pubkey.nativeLoader ∉ a.keys)
    (native : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (wallet : Wallet (b.get k)) (point : Crypto.Ed25519.isOnCurve k.bytes = true)
    (less : (next.get k).lamports < (b.get k).lamports) :
    (∃ (i : Nat) (sig : ByteArray), v.signatures[i]? = some sig ∧ v.txn.staticKeys[i]? = some k ∧
      Wire.verifySignature v.message sig k.bytes = true) ∨
    BaseSigned v.txn a.keys (record b v.txn a o) k := by
  rcases debit_signed ha ran run (packet_signed v) noLoader native wallet less with ⟨i, lt, hi⟩ | derived | seeded
  · obtain ⟨sig, k', hs, hk, ok⟩ := v.signer_verified (i := i) (decide_eq_true lt)
    rw [hi] at hk
    cases hk
    exact .inl ⟨i, sig, hs, hi, ok⟩
  · exact absurd derived (not_derived point)
  · exact .inr seeded

/-- **A run that uses no seeds takes lamports from a key pair's wallet only under a verified signature of its key.** -/
theorem debit_verified_plain {raw : ByteArray} (v : Wire.VerifiedTxn raw) {b next : SlotBank} {a : Admitted}
    {o : TxnOutcome} {k : Pubkey} (ha : admitTxn b.toBank v.txn = .ok a) (ran : executeTxn b.toBank v.txn = .ok o)
    (run : b.commit v.txn o = .ok next) (noLoader : Pubkey.nativeLoader ∉ a.keys)
    (native : (b.get Pubkey.systemProgram).owner = Pubkey.nativeLoader)
    (wallet : Wallet (b.get k)) (point : Crypto.Ed25519.isOnCurve k.bytes = true)
    (plain : NoSeeds a.keys (record b v.txn a o)) (less : (next.get k).lamports < (b.get k).lamports) :
    ∃ (i : Nat) (sig : ByteArray), v.signatures[i]? = some sig ∧ v.txn.staticKeys[i]? = some k ∧
      Wire.verifySignature v.message sig k.bytes = true :=
  (debit_verified v ha ran run noLoader native wallet point less).resolve_right (plain.not_base k)

#assert_std_axioms wallet_kept debit_signed taken_signed NoSeeds.not_base not_derived packet_signed debit_verified debit_verified_plain

end SolanaLift.WalletSigns
