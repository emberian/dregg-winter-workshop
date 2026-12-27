-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalCreditClose

/-! # Native recipient credit and the outbox refund -/

namespace SolanaLift.Vault.Clean.Credit
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit AccountScan ClaimPath
open PanZk.Zkvm.SolanaSquared.Book (Dg settlerSentinel)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

variable {S : Runtime} {c D l n : Nat} {g₀ g u m z : GuestMem} {A L : Nat → Nat}

/-- The checked addition at an actual credit store, in natural numbers. -/
private theorem add {r a : Nat} {to amount : E} (f : Flat u)
    (ptr : to.val u = some (.ofNat a)) (h : Eval S n (credit r to amount) u m) :
    ∃ x, amount.val u = some x ∧ lamportsOf m a = lamportsOf u a + x.toNat := by
  unfold credit at h
  obtain ⟨j,check,write⟩ := all_ok h
  obtain ⟨guard,unchanged⟩ := must_ok check
  subst j
  obtain ⟨x,y,hx,hy,le⟩ := le_held guard
  obtain ⟨top,old,ht,ho,rfl⟩ := E.bin_some hy
  cases ht
  have rd := ptr_ld (by decide) ptr ho
  have store := Res.of_ok write
  change (to.val u).bind (fun b => ((w8 to aLamports + amount).val u).bind
    (fun v => u.store .b8 (b + off (.ofNat aLamports)) v)) = some m at store
  have val : (w8 to aLamports + amount).val u = some (old + x) := by
    change ((w8 to aLamports).val u).bind (fun a => (amount.val u).map (a + ·)) = _
    rw [ho,hx]; rfl
  rw [ptr,Option.bind_some,val,Option.bind_some,ofNat_off _ (by decide)] at store
  have big : (0xffffffffffffffff : UInt64).toNat = 2^64 - 1 := rfl
  have := old.toNat_lt
  change x.toNat ≤ (0xffffffffffffffff - old).toNat at le
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le,big]; omega),big] at le
  refine ⟨x,hx,?_⟩
  unfold lamportsOf
  rw [num_of rd, num_of (store_load f store), UInt64.toNat_add]; omega

private def nativeHead := native.list.take 3
private def preceding : List Stm := [
  rent,
  must 433 (le (at_ cAmount) (w8 (at_ cVault) aLamports)),
  must 433 (le (least (lit vaultV3Len)) (.lit 0xffffffffffffffff - vf (at_ cVault) v3SolReserve)),
  must 433 (le (least (lit vaultV3Len) + vf (at_ cVault) v3SolReserve)
    (w8 (at_ cVault) aLamports - at_ cAmount)),
  debit 433 (at_ cVault) (at_ cAmount)]

private def beforeCredit := Stm.all preceding
private def send := credit 433 (at_ cDest) (at_ cAmount)
private def pay := paySolFromVault 433 (at_ cVault) (at_ cDest) (at_ cAmount)
private def beforePay := Stm.seq front (.all nativeHead)
private def early := (2,aLamports) :: keys 2 aKey

private def preparedNative (s : AccountScan.St) : Bool :=
  matchedKey s 2 aKey cxRecipient && s.fresh.contains (2,aLamports) &&
  decide (cellAt s.cells .b8 cAmount = some (.ix cxAmount)) &&
  decide (cellAt s.cells .b8 cDest = some (.ptr 2 0)) &&
  s.facts.any fun f => decide ((JmpCond.eq, HV.ix cxDecimals, HV.lit 0) = f)

private def ok (c : Nat) (p : Stm) : Bool :=
  ends (Watch.vault c (some 0) [] (.ix cxAmount) [] early false)
    statements p preparedNative

private theorem preparedBoth : [4,5,8].all (fun i =>
    ok i beforePay && ok i (.seq beforePay beforeCredit)) = true := by decide +kernel

private theorem at_payment {p : Stm} (T : Calls S) (B : Began g₀ g c A L D l)
    (v : IsVault g (D+l) (A 0)) (hc : c ∈ [4,5,8]) (test : ok c p = true)
    (run : Eval S n p g u) :
    Flat u ∧ dgOf g (.ofNat (A 2 + aKey)) = (shown g D).recipient ∧
    (shown g D).decimals = 0 ∧ lamportsOf u (A 2) = lamportsOf g (A 2) ∧
    (at_ cDest).val u = some (.ofNat (A 2)) ∧ (at_ cAmount).val u = some ⟨(shown g D).amount⟩ := by
  have h0 := (by decide : ∀ i ∈ [4,5,8], 0 < i) c hc
  obtain ⟨s,h,I⟩ := Watch.ran T B h0 v run test
    (fun _ h => by cases h; exact ⟨h0,rfl⟩) (by simp) (by simp) Watch.ix_amt
  simp only [preparedNative,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨name,fresh⟩,amt⟩,ptr⟩,decs⟩ := h
  obtain ⟨x,hx⟩ := I.core.cell_there amt
  obtain ⟨a,ha⟩ := I.core.cell_there ptr
  have amount : wd g (D+cxAmount) = some x := I.core.cell amt hx
  obtain ⟨_,hf,e⟩ := List.any_eq_true.mp decs
  rw [← of_decide_eq_true e] at hf
  obtain ⟨d,w,hd,hw,eq⟩ := (I.core.facts _ _ _ hf).2.2
  have z : d = 0 := (show d = w by simpa [evalJcc64] using eq).trans hw
  have dec : wd g (D+cxDecimals) = some d := hd
  have lam : wd u (A 2 + aLamports) = wd g (A 2 + aLamports) := (I.core.fresh _ _ fresh).2.2
  refine ⟨I.core.flat,matched_key B.flat I.core name,?_,?_,
    (at_val ..).trans (ha.trans (congrArg some (I.core.cell ptr ha).2.2)),?_⟩
  · unfold shown; rw [wAt_load B.flat dec,z]; rfl
  · unfold lamportsOf num; rw [lam]
  · unfold shown; rw [at_val,wAt_load B.flat amount]; exact hx

theorem native_payment (T : Calls S) (B : Began g₀ g c A L D l)
    (v : IsVault g (D+l) (A 0)) (hc : c ∈ [4,5,8])
    (pre : Eval S n front g u) (branch : Eval S n native u m) :
    dgOf g (.ofNat (A 2 + aKey)) = (shown g D).recipient ∧
    (shown g D).decimals = 0 ∧
    lamportsOf m (A 2) = lamportsOf g (A 2) + (shown g D).amount.toNat := by
  have text : native = Stm.all (nativeHead ++ [pay]) := by decide +kernel
  rw [text] at branch
  obtain ⟨a,r,h⟩ := Tail.cut nativeHead [pay] branch
  have q : Eval S n beforePay g a := seq pre r
  have cert := Bool.and_eq_true_iff.mp (List.all_eq_true.mp preparedBoth c hc)
  rcases unless_ok h with ⟨e,rfl⟩ | ⟨_,go⟩
  · obtain ⟨_,who,dec,lam,_,amount⟩ := at_payment T B v hc cert.1 q
    obtain ⟨x,hx,hy⟩ := eq_held e
    cases hy
    have z := congrArg UInt64.toNat (Option.some.inj (amount.symm.trans hx))
    change (shown g D).amount.toNat = 0 at z
    exact ⟨who,dec,by rw [z,Nat.add_zero,lam]⟩
  · have split : ∃ b, Eval S n beforeCredit a b ∧ Eval S n send b m := by
      obtain ⟨b,hb,hc⟩ := Tail.cut preceding [send] go
      exact ⟨b,hb,hc⟩
    obtain ⟨b,rb,rc⟩ := split
    obtain ⟨f,who,dec,lam,ptr,amount⟩ := at_payment T B v hc cert.2 (seq q rb)
    obtain ⟨x,hx,sum⟩ := add f ptr rc
    rw [lam,Option.some.inj (hx.symm.trans amount)] at sum
    exact ⟨who,dec,sum⟩

private def clear := [
  otherKey 5 (at_ cOutbox) (at_ cOpener),
  fillZero (at_ cOutbox + lit aData) (w8 (at_ cOutbox) aLen)]
private def refund := credit 6 (at_ cOpener) (w8 (at_ cOutbox) aLamports)
private def clearRest := [
  Stm.st .b8 (at_ cOutbox) aLamports 0,
  .st .b8 (at_ cOutbox) aLen 0, zero 32 (at_ cOutbox) aOwner]

private def paid := Stm.seq front native
private def emptied := Stm.seq paid (.all clear)
private def refunded := Stm.seq emptied refund
private def refundReady (s : AccountScan.St) : Bool :=
  decide (cellAt s.cells .b8 cOpener = some (.ptr 3 0)) &&
  decide (cellAt s.cells .b8 cOutbox = some (.ptr 1 0)) &&
  s.fresh.contains (1,aLamports)

private theorem checkedRefund : [4,5,8].all (fun c =>
    retains true false paid (.all clear) c &&
    retains true false refunded (.all clearRest) c &&
    ends (Watch.vault c (some 0) [] (.ix cxAmount) [] [(1,aLamports)] false)
      statements emptied refundReady) = true := by decide +kernel

private theorem rent_return (T : Calls S) (B : Began g₀ g c A L D l)
    (v : IsVault g (D+l) (A 0)) (hc : c ∈ [4,5,8])
    (run : Eval S n paid g m)
    (last : Eval S n (close (at_ cOutbox) (at_ cOpener)) m z) (same : A 2 = A 3) :
    lamportsOf z (A 2) = lamportsOf m (A 2) + lamportsOf g (A 1) := by
  have two := (by decide : ∀ i ∈ [4,5,8], 2 < i) c hc
  have h0 : 0 < c := by omega
  have cert := List.all_eq_true.mp checkedRefund c hc
  simp only [Bool.and_eq_true] at cert
  obtain ⟨a,empty,rest⟩ := Tail.cut clear (refund :: clearRest) last
  obtain ⟨b,send,tail⟩ := all_cut (a := refund) (l := clearRest) (by decide) rest
  have ready : Eval S n emptied g a := seq run empty
  have first := finish_words true false T B v two cert.1.1 run empty (by simp)
  have final := finish_words true false T B v two cert.1.2 (seq ready send) tail (by simp)
  obtain ⟨s,h,I⟩ := Watch.ran T B h0 v ready cert.2
    (fun _ h => by cases h; exact ⟨h0,rfl⟩) (by simp) (by simp) Watch.ix_amt
  simp only [refundReady,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  obtain ⟨⟨who,ob⟩,fresh⟩ := h
  obtain ⟨w,hw⟩ := I.core.cell_there who
  obtain ⟨o,ho⟩ := I.core.cell_there ob
  have tgt : (at_ cOpener).val a = some (.ofNat (A 2)) := by
    rw [same,at_val]; exact hw.trans (congrArg some (I.core.cell who hw).2.2)
  have src : (at_ cOutbox).val a = some (.ofNat (A 1)) :=
    (at_val ..).trans (ho.trans (congrArg some (I.core.cell ob ho).2.2))
  obtain ⟨x,hx,more⟩ := add first.1 tgt send
  have before : wd g (A 1 + aLamports) = some x :=
    (I.core.fresh _ _ fresh).2.2.symm.trans (ptr_ld (by decide) src hx)
  rw [show lamportsOf g (A 1) = x.toNat from num_of before,←
    (show lamportsOf a (A 2) = lamportsOf m (A 2) by
      unfold lamportsOf num; rw [first.2 aLamports (by decide)]),← more]
  unfold lamportsOf num; rw [final.2 aLamports (by decide)]

/-- The destination's balance in the final memory, including the only
possible additional credit when the opener and recipient coincide. -/
def NativeCredit (g z : GuestMem) (A : Nat → Nat)
    (x : PanZk.Zkvm.SolanaSquared.Book.ExitV3) : Prop :=
  dgOf g (.ofNat (A 2 + aKey)) = x.recipient ∧ x.decimals = 0 ∧
  (lamportsOf z (A 2) = lamportsOf g (A 2) + x.amount.toNat ∨
    A 2 = A 3 ∧ lamportsOf z (A 2) =
      lamportsOf g (A 2) + x.amount.toNat + lamportsOf g (A 1))

theorem claim_native (T : Calls S) (B : Began g₀ g c A L D l)
    (v : IsVault g (D+l) (A 0)) (r : Dispatched S g z opClaimExit)
    (direct : (shown g D).recipient ≠ settlerSentinel)
    (value : (shown g D).callHash = Dg.zero) (sol : (shown g D).mint = Dg.zero) :
    NativeCredit g z A (shown g D) := by
  have hc := r.counts B
  cases r with
  | claimExit run =>
    obtain ⟨u,m,pre,last,branch⟩ := value_path T B v run direct value
    obtain ⟨_,pay⟩ := branch.resolve_right fun no => no.1 sol
    obtain ⟨who,dec,more⟩ := native_payment T B v hc pre pay
    refine ⟨who,dec,?_⟩
    by_cases same : A 2 = A 3
    · rcases unless_ok last with ⟨_,eq⟩ | ⟨_,close⟩
      · exact .inl (eq ▸ more)
      · exact .inr ⟨same,by rw [rent_return T B v hc (seq pre pay) close same,more]⟩
    · exact .inl ((finish_native T B v hc pre pay last same).trans more)

#assert_std_axioms native_payment claim_native
end SolanaLift.Vault.Clean.Credit
