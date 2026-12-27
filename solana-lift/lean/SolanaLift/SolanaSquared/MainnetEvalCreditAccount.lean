-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalCreditSite
import SolanaLift.SolanaSquared.MainnetEvalSettledRuntime
import SolanaLift.SolanaSquared.MainnetEvalHashInputs

/-!
# What the vault writes back to the transaction table

The caller's transaction can contain other instructions. These balances
are at the two ends of this invocation, at the key read from its table.
The 165-byte check and the length frame keep the observed data words
inside the account, even when the outbox is closed.
-/

namespace SolanaLift.Vault.Clean.Credit
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit AccountScan ClaimPath
open PanZk.Zkvm.SolanaSquared.Book (Dg ExitV3 settlerSentinel)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private def watchLen := Watch.vault 8 (some 0) [] (.ix cxAmount) [] [(2,aLen)] false
private def toCheck := Stm.seq front (.all (spl.list.take 10))
private def longEnough (s : AccountScan.St) : Bool :=
  s.facts.any fun f => decide ((JmpCond.ge, HV.old 2 aLen, HV.lit (.ofNat tokenMinLen)) = f)
private theorem minimum : ends watchLen statements toCheck longEnough = true := by decide +kernel

private def watch := Watch.vault 8 (some 0) [] (.ix cxAmount) [] [] false
private def slot := (2, aLen, HV.saved (some 2) aLen)
private def initial := { AccountScan.begins watch with puts := [slot] }
private def keepsSlot : Option (Option AccountScan.St) → Bool
  | some (some s) => s.puts.contains slot
  | _ => false

private theorem has_slot {r : Option (Option AccountScan.St)} (h : keepsSlot r = true) :
    ∃ t, r = some (some t) ∧ slot ∈ t.puts := by
  match r with
  | some (some t) => exact ⟨t,rfl,List.contains_iff_mem.mp h⟩
  | some none | none => cases h

private theorem length_checked : keepsSlot
    ((claimExit.inl (fun _ => false) statements 2).bind (fun b => scan watch b initial)) = true :=
  by decide +kernel

variable {S : Runtime} {D l : Nat} {g₀ g m : GuestMem} {A L : Nat → Nat}

theorem claim_length (T : Calls S) (B : Began g₀ g 8 A L D l)
    (v : IsVault g (D+l) (A 0)) (r : Dispatched S g m opClaimExit)
    (direct : (shown g D).recipient ≠ settlerSentinel)
    (value : (shown g D).callHash = Dg.zero) (token : (shown g D).mint ≠ Dg.zero) :
    tokenMinLen ≤ (Acc.mk g (A 2)).len ∧ (Acc.mk m (A 2)).len = (Acc.mk g (A 2)).len := by
  cases r with
  | @claimExit n run =>
    obtain ⟨u,y,pre,_,branch⟩ := value_path T B v run direct value
    obtain ⟨_,pay⟩ := branch.resolve_left fun h => token h.1
    have text : spl = Stm.all (spl.list.take 10 ++ spl.list.drop 10) := by decide +kernel
    rw [text] at pay
    obtain ⟨p,checks,_⟩ := Tail.cut (spl.list.take 10) (spl.list.drop 10) pay
    obtain ⟨s,h,I⟩ := Watch.ran T B (by decide) v (seq pre checks) minimum
      (fun _ h => by cases h; exact ⟨by decide,rfl⟩) (by simp) (by simp) Watch.ix_amt
    obtain ⟨_,hf,e⟩ := List.any_eq_true.mp h
    rw [← of_decide_eq_true e] at hf
    obtain ⟨x,z,read,hz,ge⟩ := (I.core.facts _ _ _ hf).2.2
    change wd g (A 2 + aLen) = some x at read
    change z = .ofNat tokenMinLen at hz
    subst z
    have enough : tokenMinLen ≤ x.toNat := by
      simpa [evalJcc64, UInt64.le_iff_toNat_le, tokenMinLen] using ge
    change tokenMinLen ≤ num g (A 2 + aLen) ∧ num m (A 2 + aLen) = num g (A 2 + aLen)
    rw [num_of read]
    refine ⟨enough,?_⟩
    let Γ := Watch.ctx S g 8 A L D l 0 ((wd g (D+cxAmount)).getD 0)
    have F : Fits watch Γ := Watch.fits B (by decide) v (fun _ e => by cases e; exact ⟨by decide,rfl⟩)
      (by simp) (by simp) Watch.ix_amt (by decide)
    have i := begins_ok F
    have start : AccountScan.Inv watch Γ initial g := by
      refine ⟨{ i.core with puts := ?_ },
        fun on => ⟨(i.track on).res,(i.track on).lam,(i.track on).zero,(i.track on).covered⟩⟩
      intro j o val h
      cases List.mem_singleton.mp h
      exact ⟨by change 2 < 8; decide,by decide,rfl,x,read,read⟩
    obtain ⟨t,h,mem⟩ := has_slot length_checked
    obtain ⟨body,hb,pass⟩ := Option.bind_eq_some_iff.mp h
    have eval := inl_ok (keep := fun _ => false) (fs' := statements)
      (fun _ h => by cases h) (n+1) 2 claimExit hb (Nat.le_refl _) run
    obtain ⟨s,eq,out⟩ := scan_ok F T (fun e => by cases e) body start pass eval
    cases eq
    obtain ⟨_,_,_,a,ha,old⟩ := out.core.puts _ _ _ mem
    change wd g (A 2 + aLen) = some a at old
    cases read.symm.trans old
    exact num_of ha

/-- The destination's key fields and the balance equation hold at the
return from the vault handler. -/
structure Credited (g m : GuestMem) (A : Nat → Nat) (x : ExitV3) : Prop where
  destination : Destination g A x
  finalMint : mintOf m (A 2) = x.mint
  finalOwner : authorityOf m (A 2) = x.recipient
  balance : tokensOf m (A 2) = tokensOf g (A 2) + x.amount.toNat

#assert_std_axioms claim_length
end SolanaLift.Vault.Clean.Credit

namespace SolanaLift.SolanaSquared.Whole
open Trjitt.Sbpf SolanaLift.Vault SolanaLift.Vault.Clean
open SolanaLift.Vault.Clean.Credit SolanaLift.Asm
open SolanaLift.Vault.AccountScan (num num_of)
open PanZk.Zkvm.SolanaSquared.Book (Dg ExitV3 settlerSentinel)
open Dsig.LastProof.Ext

set_option autoImplicit false
set_option maxHeartbeats 1000000

def tokenField (a : Svm.Account) (off : Nat) : Dg :=
  dg4 fun i => Svm.loadLE64 a.data (off + 8 * i) 8

/-- The same transaction account, looked up by its address in both
tables. Mint and token-account authority are fields of its data. -/
structure TokenCredit (old new : Svm.Account) (x : ExitV3) : Prop where
  size : tokenMinLen ≤ old.data.size ∧ new.data.size = old.data.size
  before : tokenField old tkMint = x.mint ∧ tokenField old tkOwner = x.recipient
  after : tokenField new tkMint = x.mint ∧ tokenField new tkOwner = x.recipient
  balance : custodyWord new tkAmount = custodyWord old tkAmount + x.amount.toNat

private theorem fields_of_account {x : Acc} {a : Svm.Account} {g : GuestMem} {p : Nat}
    (sound : Sound x) (shows : Ran.ShowsA x a) (same : x.Like ⟨g,p⟩)
    (flat : Flat g) (len : tokenMinLen ≤ x.len) :
    mintOf g p = tokenField a tkMint ∧ authorityOf g p = tokenField a tkOwner ∧
      tokensOf g p = custodyWord a tkAmount := by
  have read (o : Nat) (ho : o + 8 ≤ tokenMinLen) :
      wd g (p + (aData + o)) = some (Svm.loadLE64 a.data o 8) :=
    (same.data o (Nat.le_trans ho len)).trans (shows.word sound (by
      rw [← shows.len_eq]; exact Nat.le_trans ho len))
  have key (o : Nat) (ho : o ≤ 32) :
      dgOf g (.ofNat (p + (aData + o))) = tokenField a o := by
    apply Life.dg4_congr
    intro i hi
    rw [ofNat_add, Nat.add_assoc, Nat.add_assoc aData, wAt_load flat (read (o + 8*i) (by
      unfold tokenMinLen; omega))]
  exact ⟨key _ (by decide), key _ (by decide),num_of (read tkAmount (by decide))⟩

variable {ι M : Type} {d : Deployment Ext ι M} {x : Ran.Event} {g m : GuestMem}
  {c D l : Nat} {A : Nat → Nat}

/-- Convert a memory result to the SVM before/after account at the
destination key. Positive payment establishes the change required to
select that account at write-back. -/
theorem token_table (a : CleanAssumes d) (hx : x ∈ d.history)
    (turn : Turn d.setup.day x.course.runtime d.setup.keccak d.setup.program d.setup.vaults
      d.setup.asked x.past.before x.past.after g m c A D l) (two : 2 < c)
    (flat : Flat g) (sizes : tokenMinLen ≤ (Acc.mk g (A 2)).len ∧
      (Acc.mk m (A 2)).len = (Acc.mk g (A 2)).len)
    (nz : (ClaimPath.shown g D).amount.toNat ≠ 0) (h : Credited g m A (ClaimPath.shown g D)) :
    let k := Ran.keyOfDg (keyOf_ g A 2)
    TokenCredit (Ran.look x.course.table x.bank k) (Ran.look x.course.done.txn x.bank k)
      (ClaimPath.shown g D) := by
  obtain ⟨fc,_,ok⟩ := a.happened.custody_course a.emitted
    (fun e => a.program_ ((congrArg Ran.dgK e).trans Ran.dgK_zero))
    (fun h => h a.instructions) x hx
  have before := Ran.Event.shows_before (x := x) (a.happened.bank_fit.2 x hx) fc.clean
  let key := keyOf_ g A 2
  have old := before.shows_ (Ran.keyOfDg key)
  rw [Ran.dgK_keyOf] at old
  have prior := (turn.given_ 2 two).1
  have post := turn.after 2 two
  have len : tokenMinLen ≤ (x.past.before key).len := Nat.le_trans sizes.1 (Nat.le_of_eq prior.len_)
  have changed : x.past.before key ≠ x.past.after key := by
    intro eq
    have read := prior.data tkAmount (Nat.le_trans (by decide) len)
    change (Acc.mk g (A 2)).w tkAmount = (x.past.before key).w tkAmount at read
    rw [eq, show x.past.after key = _ from post] at read
    have eqn : tokensOf g (A 2) = tokensOf m (A 2) :=
      congrArg (fun b : Option UInt64 => (b.getD 0).toNat) read
    have := h.balance
    omega
  have new := Ran.Event.shows_changed (x := x) fc ok changed
  have final : (x.past.after key).Like ⟨m,A 2⟩ := by rw [show x.past.after key = _ from post]; exact .refl _
  have size : (x.past.after key).len = (x.past.before key).len :=
    final.len_.symm.trans (sizes.2.trans prior.len_)
  have f : Flat m := by
    have sound := turn.sound key
    rw [show x.past.after key = _ from post] at sound
    exact sound.flat
  obtain ⟨mint,owner,bal⟩ := fields_of_account (before.sound key) old prior flat len
  obtain ⟨mint',owner',bal'⟩ := fields_of_account (turn.sound key) new final f (size.symm ▸ len)
  exact ⟨⟨Nat.le_trans len (Nat.le_of_eq old.len_eq),new.len_eq.symm.trans (size.trans old.len_eq)⟩,
    ⟨mint.symm.trans h.destination.mint,owner.symm.trans h.destination.recipient⟩,
    ⟨mint'.symm.trans h.finalMint,owner'.symm.trans h.finalOwner⟩,
    bal'.symm.trans (h.balance.trans (congrArg (· + (ClaimPath.shown g D).amount.toNat) bal))⟩

#assert_std_axioms token_table
end SolanaLift.SolanaSquared.Whole
