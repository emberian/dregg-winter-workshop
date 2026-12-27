-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalCreditPath

/-!
# The outbox close after a claim

Snapshot the destination after the payment. Closing writes the outbox and
credits the opener's lamports. Even if the opener is the token account,
its token data survives. For a native destination distinct from the opener
the lamport word survives too.
-/

namespace SolanaLift.Vault.Clean.Credit
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit AccountScan

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def fields := (List.range 9).map fun i => aData + 8 * i
private def words (sol : Bool) := if sol then [aLamports] else fields

private def save (sol apart : Bool) (s : AccountScan.St) : AccountScan.St :=
  { s with
    puts := (words sol).map fun o => (2, o, .saved (some 2) o)
    apart := if apart then (2, 3) :: s.apart else s.apart }

private def kept (sol apart : Bool) (last : Stm) (c : Nat) (s : AccountScan.St) : Bool :=
  match scan (Watch.vault c (some 0) [] (.ix cxAmount) [] [] false) last (save sol apart s) with
  | some (some t) => (words sol).all fun o => t.puts.contains (2, o, .saved (some 2) o)
  | _ => false

def retains (sol apart : Bool) (p last : Stm) (c : Nat) : Bool :=
  ends (Watch.vault c (some 0) [] (.ix cxAmount) [] [] false) statements
    p (kept sol apart last c)

private def check (sol : Bool) := retains sol sol (.seq front (if sol then native else spl)) finish

private theorem checked : [4, 5, 8].all (check true) && check false 8 := by decide +kernel

variable {S : Runtime} {c D l n : Nat} {g₀ g u m z : GuestMem} {A L : Nat → Nat}

private theorem saved (sol apart : Bool) {P : AccountScan.Asked} {Γ : Ctx} {s : AccountScan.St}
    (F : Fits P Γ) (I : Inv P Γ s m) (snap : Γ.snapshot = m)
    (v : IsVault Γ.g (Γ.D + Γ.l) (Γ.A 0)) (two : 2 < Γ.c)
    (other : apart = true → Γ.A 2 ≠ Γ.A 3) : Inv P Γ (save sol apart s) m := by
  refine ⟨{ I.core with puts := ?_, apart := ?_ },
    fun on => ⟨(I.track on).res, (I.track on).lam, (I.track on).zero, (I.track on).covered⟩⟩
  · intro j o h mem
    obtain ⟨o,ho,e⟩ := List.mem_map.mp mem
    cases e
    have small : o + 8 ≤ least_ :=
      (by decide : ∀ b, ∀ k ∈ words b, k + 8 ≤ least_) sol o ho
    refine ⟨two, small, rfl, ?_⟩
    obtain ⟨x,_,hx⟩ := v.owner 3 (by decide)
    have := F.high.1
    have := F.low two
    have := F.top two
    have := span_ge (Γ.L 2)
    obtain ⟨y,hy⟩ := there_before (p := Γ.A 2 + o) F.flat hx (by omega) (by omega) (by omega)
    have rd := (load_some F.flat hy).1
    have read := load_word I.core.flat (a := .ofNat (Γ.A 2 + o)) (w := .b8) (by
      unfold Readable at rd ⊢; rw [I.core.rd]; exact rd)
    refine ⟨_,read,?_⟩
    change wd Γ.snapshot (Γ.A 2 + o) = _
    rw [snap]; exact read
  · intro j k h
    simp only [save] at h
    split at h
    · rename_i yes
      rcases List.mem_cons.mp h with e | mem
      · cases e; exact other yes
      · exact I.core.apart _ _ mem
    · exact I.core.apart _ _ h

theorem finish_words (sol apart : Bool) {p last : Stm} (T : Calls S) (B : Began g₀ g c A L D l)
    (v : IsVault g (D+l) (A 0)) (two : 2 < c) (ok : retains sol apart p last c = true)
    (pay : Eval S n p g m)
    (close : Eval S n last m z) (other : apart = true → A 2 ≠ A 3) :
    Flat z ∧ ∀ o ∈ words sol, wd z (A 2 + o) = wd m (A 2 + o) := by
  have h0 : 0 < c := by omega
  let P := Watch.vault c (some 0) [] (.ix cxAmount) [] [] false
  let Γ := { Watch.ctx S g c A L D l 0 ((wd g (D + cxAmount)).getD 0) with snapshot := m }
  have fit : P.sound = true → Fits P Γ := by
    intro sd
    have f := Watch.fits (S := S) B h0 v (self := some 0) (no := []) (held := [])
      (fresh := []) (cur := false) (amt := .ix cxAmount)
      (fun _ e => by cases e; exact ⟨h0,rfl⟩) (by simp) (by simp) Watch.ix_amt sd
    exact ⟨f.flat,f.walk,f.count,f.here,f.self,f.no,f.ours,f.alien,f.known,f.held,f.amt,f.sound⟩
  obtain ⟨s,h,I⟩ := ends_ok (P := P) (Γ := Γ) T (fun e => by cases e) ok fit pay
  have F := fit (Bool.and_eq_true_iff.mp ok).1
  have J := saved sol apart F I rfl v two other
  unfold kept at h
  split at h
  · rename_i t scan
    obtain ⟨w,e,W⟩ := scan_ok F T (fun e => by cases e) last J scan close
    cases e
    refine ⟨W.core.flat, fun o ho => ?_⟩
    obtain ⟨_,_,_,x,hx,hx'⟩ := W.core.puts _ _ _ (List.contains_iff_mem.mp (List.all_eq_true.mp h o ho))
    exact hx.trans (show wd m (A 2 + o) = some x from hx').symm
  · contradiction

theorem finish_token (T : Calls S) (B : Began g₀ g 8 A L D l) (v : IsVault g (D+l) (A 0))
    (pre : Eval S n front g u) (pay : Eval S n spl u m) (close : Eval S n finish m z) :
    Flat z ∧ ∀ o ∈ fields, wd z (A 2 + o) = wd m (A 2 + o) :=
  finish_words false false T B v (by decide) (Bool.and_eq_true_iff.mp checked).2 (seq pre pay) close (by simp)

theorem finish_native (T : Calls S) (B : Began g₀ g c A L D l) (v : IsVault g (D+l) (A 0))
    (hc : c ∈ [4,5,8]) (pre : Eval S n front g u) (pay : Eval S n native u m)
    (close : Eval S n finish m z) (other : A 2 ≠ A 3) :
    lamportsOf z (A 2) = lamportsOf m (A 2) := by
  have two := (by decide : ∀ i ∈ [4,5,8], 2 < i) c hc
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 c hc
  have H := finish_words true true T B v two ok (seq pre pay) close (fun _ => other)
  unfold lamportsOf num
  rw [H.2 aLamports (by decide)]

#assert_std_axioms finish_token finish_native
end SolanaLift.Vault.Clean.Credit
