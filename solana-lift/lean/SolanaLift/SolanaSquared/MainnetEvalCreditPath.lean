-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanClaimPath

/-!
# Following the dispatched claim to the payment branch

Split the emitted handler at the sentinel and asset tests. Evaluate them
against the very instruction words used by ClaimPath.shown, after the path
check and bitmap stores. A direct recipient is one whose bytes do not
request substitution of the outbox opener.
-/

namespace SolanaLift.Vault.Clean.Credit
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit AccountScan ClaimPath
open PanZk.Zkvm.SolanaSquared.Book (Dg ExitV3 settlerSentinel)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

abbrev Eval (S : Runtime) (n : Nat) (p : Stm) (g m : GuestMem) :=
  p.eval S statements (n + 1) 1 g = .ok m

variable {S : Runtime} {n c D l : Nat} {A L : Nat → Nat} {g₀ g m u z : GuestMem}

theorem seq {a b : Stm} (h : Eval S n a g u) (j : Eval S n b u m) : Eval S n (.seq a b) g m := by
  change (a.eval S statements (n + 1) 1 g).bind _ = _
  rw [h]
  exact j

theorem splitIf {t : Test} {a b : Stm} (h : Eval S n (.ite t a b) g m) :
    (t.val g = some true ∧ Eval S n a g m) ∨ (t.val g = some false ∧ Eval S n b g m) := by
  change (match t.val g with
    | none => Res.no
    | some true => a.eval S statements (n+1) 1 g
    | some false => b.eval S statements (n+1) 1 g) = _ at h
  split at h
  · cases h
  · exact .inl ⟨by assumption, h⟩
  · exact .inr ⟨by assumption, h⟩

/-- Use the scan to prove a checked equality of input words. Both loads
must have succeeded, even when the words are zero. -/
def matched (s : AccountScan.St) (j o p : Nat) : Bool :=
  s.facts.any fun f => decide ((JmpCond.eq, HV.old j o, HV.ix p) = f)

theorem matched_read {Γ : Ctx} {P : AccountScan.Asked} {s : AccountScan.St}
    (I : Core P Γ s m) {j o p : Nat} (h : matched s j o p = true) :
    ∃ x, wd Γ.g (Γ.A j + o) = some x ∧ wd Γ.g (Γ.D + p) = some x := by
  obtain ⟨_, hf, eq⟩ := List.any_eq_true.mp h
  rw [← of_decide_eq_true eq] at hf
  obtain ⟨x, y, hx, hy, e⟩ := (I.facts _ _ _ hf).2.2
  have : x = y := by simpa [evalJcc64] using e
  subst y
  exact ⟨x, hx, hy⟩

def matchedKey (s : AccountScan.St) (j o p : Nat) : Bool :=
  (List.range 4).all fun i => matched s j (o + 8 * i) (p + 8 * i)

theorem matched_key {Γ : Ctx} {P : AccountScan.Asked} {s : AccountScan.St}
    (F : Flat Γ.g) (I : Core P Γ s m) {j o p : Nat} (h : matchedKey s j o p = true) :
    dgOf Γ.g (.ofNat (Γ.A j + o)) = dgOf Γ.g (.ofNat (Γ.D + p)) := by
  apply Life.dg4_congr
  intro i hi
  obtain ⟨x, hx, hy⟩ := matched_read I (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  rw [ofNat_add, ofNat_add, Nat.add_assoc, Nat.add_assoc, wAt_load F hx, wAt_load F hy]

def keys (j o : Nat) := (List.range 4).map fun i => (j, o + 8 * i)

def front := Stm.all (claimExit.list.take 35)
def finish := Stm.unless (ne (at_ cClaimed) (at_ cExitsCnt)) (close (at_ cOutbox) (at_ cOpener))
def native := Stm.all [
  must 430 (eq (at_ countAt) 4),
  must 431 (eq (at_ cDecimals) 0),
  same 432 32 (at_ cDest) (lit cEffRecip) aKey 0,
  paySolFromVault 433 (at_ cVault) (at_ cDest) (at_ cAmount)]

/-- Select the existing SPL arm. The text equalities also check the
positions of the cut and the recovery branch against the program. -/
def spl := match claimExit.list[36]? with
  | some (.ite _ _ (.ite _ _ b)) => b
  | _ => .refuse 440

private def choose := Stm.ite Watch.isCall claimCallBranch (.ite Watch.exitSol native spl)
private def resolve := Stm.ite (isAllFf32 ixd cxRecipient)
  (.all [need 414 [eq (any32 ixd cxCallHash) 0, eq (at_ countAt) 4],
    copy 32 (lit cEffRecip) (at_ cOutbox) 0 (aData + obOpener)]) .skip
private theorem text : claimExit =
    Stm.all (claimExit.list.take 35 ++ [resolve, choose, finish]) := by decide +kernel

private def hasDataPtr (s : AccountScan.St) : Bool :=
  decide (cellAt s.cells .b8 dataAt = some (.data 0))

private theorem ptr_scan : [4, 5, 8].all (fun c =>
    ends (Watch.vault c (some 0) [] (.ix cxAmount) [] [] false) statements front hasDataPtr) = true :=
  by decide +kernel

/-- The instruction reads at the branch are from the original input. -/
private def Reads (u g : GuestMem) (D : Nat) : Prop :=
  ∀ o, o < 32768 → ∀ x, (w8 ixd o).val u = some x → wd g (D + o) = some x

private theorem reads (T : Calls S) (B : Began g₀ g c A L D l) (v : IsVault g (D+l) (A 0))
    (hc : c ∈ [4,5,8]) (pre : Eval S n front g u) : Reads u g D := by
  have h0 := (by decide : ∀ i ∈ [4,5,8], 0 < i) c hc
  obtain ⟨s, ok, I⟩ := Watch.ran T B h0 v pre (List.all_eq_true.mp ptr_scan c hc)
    (fun _ h => by cases h; exact ⟨h0, rfl⟩) (by simp) (by simp) Watch.ix_amt
  have ptr := of_decide_eq_true ok
  obtain ⟨x, hx⟩ := I.core.cell_there ptr
  have eq : x = .ofNat D := (I.core.cell ptr hx).2
  subst x
  intro o ho x read
  change (wd u dataAt).bind (fun a => u.load .b8 (a + off (.ofNat o))) = some x at read
  rw [show wd u dataAt = _ from hx, Option.bind_some, ofNat_off _ ho] at read
  have hi := B.walked.high
  refine Eq.trans (load_same B.flat I.core.flat I.core.rd (a := .ofNat (D+o)) ?_).symm read
  intro a low _
  rw [lit_toNat (by omega)] at low
  exact I.core.inst _ (by show D ≤ _; omega)

private theorem four {o : Nat} {op : Bop} {x : UInt64} (F : Flat g)
    (R : Reads u g D) (ho : o < 32000)
    (v : (E.bin op (.bin op (.bin op (w8 ixd o) (w8 ixd (o+8)))
      (w8 ixd (o+16))) (w8 ixd (o+24))).val u = some x) :
    ∃ a b c d : UInt64, x = op.val (op.val (op.val a b) c) d ∧
      dgOf g (.ofNat (D + o)) = ⟨a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec⟩ := by
  obtain ⟨abc,d,habc,hd,rfl⟩ := E.bin_some v
  obtain ⟨ab,c,hab,hc,rfl⟩ := E.bin_some habc
  obtain ⟨a,b,ha,hb,rfl⟩ := E.bin_some hab
  refine ⟨a,b,c,d,rfl,?_⟩
  have word (i : Nat) (hi : i < 4) (v : UInt64) (hv : (w8 ixd (o + 8*i)).val u = some v) :
      wAt g (.ofNat (D+o) + .ofNat (8*i)) = v := by
    rw [ofNat_add, Nat.add_assoc, wAt_load F (R _ (by omega) v hv)]
  simp only [dgOf, dg4, word 0 (by decide) a ha, word 1 (by decide) b hb,
      word 2 (by decide) c hc, word 3 (by decide) d hd]

private theorem ones {a b : UInt64} (e : a &&& b = 0xffffffffffffffff) :
    a = 0xffffffffffffffff ∧ b = 0xffffffffffffffff := by
  have h := congrArg UInt64.toNat e
  have big : (0xffffffffffffffff : UInt64).toNat = 2^64 - 1 := rfl
  rw [UInt64.toNat_and, big] at h
  have l : a.toNat &&& b.toNat ≤ a.toNat := Nat.and_le_left
  have r : a.toNat &&& b.toNat ≤ b.toNat := Nat.and_le_right
  have := a.toNat_lt
  have := b.toNat_lt
  constructor <;> apply UInt64.toNat_inj.mp <;> rw [big] <;> omega

private theorem zero {o : Nat} {x : UInt64} (F : Flat g) (R : Reads u g D)
    (ho : o < 32000) (h : (any32 ixd o).val u = some x) :
    dgOf g (.ofNat (D + o)) = Dg.zero ↔ x = 0 := by
  obtain ⟨a,b,c,d,rfl,q⟩ := four F R ho h
  rw [q, Bop.val, Bop.val, Bop.val, Watch.or_zero]
  constructor
  · intro eq
    exact ⟨UInt64.eq_of_toBitVec_eq (congrArg Dg.a eq), UInt64.eq_of_toBitVec_eq (congrArg Dg.b eq),
      UInt64.eq_of_toBitVec_eq (congrArg Dg.c eq), UInt64.eq_of_toBitVec_eq (congrArg Dg.d eq)⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

/-- A direct value exit takes the branch of the mint in the hashed leaf. -/
theorem value_path (T : Calls S) (B : Began g₀ g c A L D l) (v : IsVault g (D+l) (A 0))
    (r : Eval S n claimExit g z)
    (direct : (shown g D).recipient ≠ settlerSentinel) (value : (shown g D).callHash = Dg.zero) :
    ∃ u m, Eval S n front g u ∧ Eval S n finish m z ∧
      (((shown g D).mint = Dg.zero ∧ Eval S n native u m) ∨
       ((shown g D).mint ≠ Dg.zero ∧ Eval S n spl u m)) := by
  have hc := (Dispatched.claimExit r).counts B
  rw [text] at r
  obtain ⟨u, pre, rest⟩ := Tail.cut (claimExit.list.take 35) [resolve, choose, finish] r
  have R := reads T B v hc pre
  obtain ⟨a, res, rest⟩ := all_ok rest
  obtain ⟨m, pay, last⟩ := all_ok rest
  refine ⟨u,m,pre,last,?_⟩
  rcases splitIf res with ⟨test,_⟩ | ⟨_,skip⟩
  · obtain ⟨x,hx,hw⟩ := eq_held test
    cases hw
    obtain ⟨a,b,c,d,e,dg⟩ := four B.flat R (o := cxRecipient) (by decide) hx
    obtain ⟨abc,rfl⟩ := ones e.symm
    obtain ⟨ab,rfl⟩ := ones abc
    obtain ⟨rfl,rfl⟩ := ones ab
    exact (direct dg).elim
  cases skip
  rcases splitIf pay with ⟨test,_⟩ | ⟨_,asset⟩
  · obtain ⟨x,y,hx,hy,no⟩ := ne_held test
    cases hy
    exact (no ((zero B.flat R (o := cxCallHash) (by decide) hx).mp value)).elim
  rcases splitIf asset with ⟨test,run⟩ | ⟨test,run⟩
  · obtain ⟨x,hx,hz⟩ := eq_held test
    cases hz
    exact .inl ⟨(zero B.flat R (o := cxMint) (by decide) hx).mpr rfl,run⟩
  · obtain ⟨x,y,hx,hy,no⟩ := eq_false test
    cases hy
    exact .inr ⟨fun h => no ((zero B.flat R (o := cxMint) (by decide) hx).mp h),run⟩

#assert_std_axioms value_path matched_key
end SolanaLift.Vault.Clean.Credit
