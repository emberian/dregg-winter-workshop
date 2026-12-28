-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.AccountScanCalls
import SolanaLift.Vault.AccountScanRuntime
import SolanaLift.Vault.World
import SolanaLift.Vault.Bystanders
import SolanaLift.Vault.CommitteeVouch

/-!
# Byte ranges protected by a full-vault handler

Use the checked account scan on the full program's statements. The
configuration watches a vault in any table position, including repeated
references. The result applies to successful runs and specifies exactly
the protected byte ranges. Lamports are outside those ranges.
-/

namespace SolanaLift.Vault.GuardScan
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Life AccountScan

set_option autoImplicit false

/-- The protected byte ranges of `A wi` are preserved from `g` to `m`. -/
def ProtEq (prot : List (Nat × Nat)) (aw : Nat) (g m : GuestMem) : Prop :=
  ∀ p ∈ prot, bytesAt m (.ofNat (aw + p.1)) p.2 = bytesAt g (.ofNat (aw + p.1)) p.2

/-- Protected vault ranges: header, immutable metadata (`vExecution`, `vWindSlots`, `vEntries`),
committee (`vCommittee`), frozen flag (`vFrozen`), settle-only fields (`vSeq`, `vInbox`, `vInboxChain`),
and queue fields (`vDeposits`, `vChain`, `vResolved`). -/
def vaultAllProt : List (Nat × Nat) :=
  [(aKey, 32), (aOwner, 32), (aLen, 8), (aData, 8),
   (aData + vCommittee, bodyLen),
   (aData + vSeq, 8), (aData + vDeposits, 8), (aData + vChain, 32),
   (aData + vInbox, 8), (aData + vInboxChain, 32),
   (aData + vWindSlots, 8), (aData + vFrozen, 1),
   (aData + vExecution, 32), (aData + vResolved, 8), (aData + vEntries, 1)]

def vaultFreezeProt : List (Nat × Nat) :=
  vaultAllProt.filter fun p => p.1 != aData + vFrozen

/-- The program address and the vault header are read at dispatch.
No other account is presumed distinct. -/
def watch (c : Nat) (prot : List (Nat × Nat)) : AccountScan.Asked where
  c := c
  self := none
  ours := true
  known := [(aLen, .ofNat vaultLen), (aData, vaultTag_)]
  fixed := prot.map fun p => (p.1, some p.2)
  amt := .lit 0

def guarded (c : Nat) (prot : List (Nat × Nat)) (body : Stm) : Bool :=
  ends (watch c prot) statements body (fun _ => true)

variable {S : Runtime} {g₀ g m : GuestMem} {c D l i n d : Nat} {A L : Nat → Nat}
  {prot : List (Nat × Nat)}

/-- A positive scan guarantees byte preservation, including the full
committee and the vault's execution identity when those are watched. -/
theorem guarded_ok (H : Calls S) (B : Began g₀ g c A L D l) (W : Whole g D l)
    (hi : i < c) (v : IsVault ⟨g,A i⟩ (progOf g D l))
    {body : Stm} (check : guarded c prot body = true)
    (run : body.eval S statements (n + 1) d g = .ok m) :
    Flat m ∧ (memOf m).rd = (memOf g).rd ∧ ProtEq prot (A i) g m := by
  let Γ : Ctx := ⟨S,g,c,A,L,D,l,i,0,g,True⟩
  have fit : (watch c prot).sound = true → Fits (watch c prot) Γ := by
    intro sd
    refine ⟨B.flat,B.walked,rfl,hi,fun _ e => (by cases e),fun _ _ h => (by cases h),
      ?_,fun h => (by cases h),?_,fun _ h => (by cases h),fun _ h => h,sd⟩
    · intro _ j hj
      have big : aOwner + 32 ≤ aData + growth := by decide
      obtain ⟨x,hx⟩ := W.there B hi (o := aOwner + 8*j) (by omega)
      obtain ⟨y,hy⟩ := W.prog B hj
      exact hx.trans ((congrArg some ((own_iff W B hi).1 v.own j hj x hx y hy)).trans hy.symm)
    · intro x hx
      simp only [watch,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · have len := v.len
        change ((wd g (A i + aLen)).getD 0).toNat = vaultLen at len
        rw [B.walked.walk.len i hi,Option.getD_some] at len
        change wd g (A i + aLen) = some (.ofNat vaultLen)
        rw [B.walked.walk.len i hi,← len,UInt64.ofNat_toNat]
      · exact v.tag
  obtain ⟨_,_,inv⟩ := ends_ok (Γ := Γ) H (fun e => by cases e) check fit run
  refine ⟨inv.core.flat,inv.core.rd,?_⟩
  intro p hp
  have fixed : (p.1,some p.2) ∈ (watch c prot).fixed :=
    List.mem_map.mpr ⟨p,hp,rfl⟩
  unfold guarded ends at check
  rw [Bool.and_eq_true] at check
  have ok := (fit check.1).sound
  simp only [AccountScan.Asked.sound,Bool.and_eq_true] at ok
  have bound : p.1 + p.2 ≤ AccountScan.least_ :=
    Nat.le_of_ble_eq_true (List.all_eq_true.mp ok.1.1.2 _ fixed)
  have high := B.walked.high
  have top := B.walked.walk.top i hi
  have room : AccountScan.least_ ≤ span (L i) := by unfold AccountScan.least_ span; omega
  apply List.map_congr_left
  intro j hj
  have lt := List.mem_range.mp hj
  apply inv.core.fixed trivial _ fixed
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change A i + p.1 ≤ (UInt64.ofNat (A i + p.1) + UInt64.ofNat j).toNat ∧
    (UInt64.ofNat (A i + p.1) + UInt64.ofNat j).toNat < A i + p.1 + p.2
  rw [ofNat_add,lit_toNat (by omega)]
  omega

theorem close_guarded : guarded 3 vaultAllProt depositClose = true := by decide +kernel

theorem check_guarded : guarded 3 vaultAllProt Settle.checkSettle = true := by decide +kernel

theorem freeze_guarded : guarded 1 vaultFreezeProt freeze = true := by decide +kernel

theorem freeze_preserves (H : Calls S) (B : Began g₀ g 1 A L D l) (W : Whole g D l)
    (v : IsVault ⟨g,A 0⟩ (progOf g D l))
    (run : freeze.eval S statements (n + 1) d g = .ok m) :
    ProtEq vaultFreezeProt (A 0) g m :=
  (guarded_ok H B W (by decide : 0 < 1) v freeze_guarded run).2.2

theorem shown_guarded : guarded 4 vaultAllProt Settle.checkSettle = true := by decide +kernel

/-- Interpret a preserved range as the same successful load. The offset
is relative to that range, with no alignment assumption. -/
private theorem kept_load {base len off : Nat} {w : MemWidth} {x : UInt64}
    (F : Flat g) (F' : Flat m) (rd : (memOf m).rd = (memOf g).rd)
    (keep : bytesAt m (.ofNat base) len = bytesAt g (.ofNat base) len)
    (inside : off + size w ≤ len) (read : g.load w (.ofNat (base + off)) = some x) :
    m.load w (.ofNat (base + off)) = some x := by
  obtain ⟨readable,rfl⟩ := load_some F read
  have ok : Readable m (.ofNat (base + off)) (size w) := fun j hj => by
    rw [rd]
    exact readable j hj
  rw [load_word F' ok]
  refine congrArg some (wordOf_congr fun j hj => ?_)
  have small : off + j < len := by omega
  have eq := congrArg (fun xs => xs[off+j]?) keep
  simp only [bytesAt, List.getElem?_map, List.getElem?_range small,
    Option.map_some, Option.some.injEq] at eq
  rw [ofNat_add, Nat.add_assoc]
  rwa [ofNat_add] at eq

theorem committee_of_bytes {a : Nat} (F : Flat g) (flat : Flat m)
    (rd : (memOf m).rd = (memOf g).rd)
    (keep : bytesAt m (.ofNat (a + (aData + vCommittee))) bodyLen =
      bytesAt g (.ofNat (a + (aData + vCommittee))) bodyLen)
    {vn vf vq : UInt64} (sc : Settle.SoundCommittee g a vn vf vq) :
    Settle.SoundCommittee m a vn vf vq := by
  have copy (o : Nat) (ho : o + 4 ≤ bodyLen) (x : UInt64)
      (read : g.load .b4 (.ofNat (a + (aData + vCommittee + o))) = some x) :
      m.load .b4 (.ofNat (a + (aData + vCommittee + o))) = some x := by
    rw [← Nat.add_assoc] at read ⊢
    exact kept_load (w := .b4) (off := o) F flat rd keep ho read
  exact ⟨copy 104 (by decide) _ sc.readN,copy 108 (by decide) _ sc.readF,
    copy 112 (by decide) _ sc.readQ,sc.le64,sc.qLeN,sc.quorum⟩

private theorem protected_body {body : Stm}
    (which : (c,body) ∈ [(1,freeze),(3,depositClose),(3,Settle.checkSettle),(4,Settle.checkSettle)]) :
    ∃ ranges, guarded c ranges body = true ∧ (aData + vCommittee,bodyLen) ∈ ranges := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at which
  rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨vaultFreezeProt,freeze_guarded,by decide⟩
  · exact ⟨vaultAllProt,close_guarded,by decide⟩
  · exact ⟨vaultAllProt,check_guarded,by decide⟩
  · exact ⟨vaultAllProt,shown_guarded,by decide⟩

/-- The actual three committee words used by SETTLE survive each of
these intervening calls, even when the vault appears more than once. -/
theorem committee_preserved (H : Calls S) (B : Began g₀ g c A L D l) (W : Whole g D l)
    (hi : i < c) (v : IsVault ⟨g,A i⟩ (progOf g D l))
    {body : Stm} (which : (c,body) ∈ [(1,freeze),(3,depositClose),
        (3,Settle.checkSettle),(4,Settle.checkSettle)])
    (run : body.eval S statements (n+1) d g = .ok m)
    {vn vf vq : UInt64} (sc : Settle.SoundCommittee g (A i) vn vf vq) :
    Settle.SoundCommittee m (A i) vn vf vq := by
  obtain ⟨ranges,scan,member⟩ := protected_body which
  obtain ⟨flat,rd,eq⟩ := guarded_ok H B W hi v scan run
  have keep := eq (aData + vCommittee,bodyLen) member
  exact committee_of_bytes (a := A i) B.flat flat rd keep sc

/-- FLOW reads the vault at index 1. Its loop writes a separate check
account. Include the sequence, inbox endpoint, execution key and
committee fields used when reconstructing settlement. -/
def flowReads : List (MemWidth × Nat) :=
  [(.b4,aData + vCommittee + 104), (.b4,aData + vCommittee + 108),
   (.b4,aData + vCommittee + 112), (.b1,aData + vEntries),
   (.b8,aData + vSeq), (.b8,aData + vInbox)] ++
  (List.range 4).map (fun j => (.b8,aData + vInboxChain + 8*j)) ++
  (List.range 4).map (fun j => (.b8,aData + vExecution + 8*j))

def readsOld (r : Nat) (o : After) : Bool :=
  o.rest = [] && flowReads.all fun p =>
    decide (p.2 + size p.1 ≤ 10328 ∧
      Sym.look p.1 r p.2 o.sym.cells = some (.old p.1 r p.2))

theorem flow_sweep :
    sweeps 3 (fun who => flowsJ (who 2 + 1)) Settle.flows 2000
      (fun who o => readsOld (who 1 + 1) o.at_) = true := by decide +kernel

/-- Follow the alias representative selected by the account walk.
The successful reads themselves are preserved at the original pointer. -/
theorem flow_reads_kept (T : Tidy' S) (Y : SystemDoes S) (B : Began g₀ g c A L D l)
    (run : Settle.flows.eval S statements (n+1) d g = .ok m) :
    ∀ p ∈ flowReads, ∀ x, g.load p.1 (.ofNat (A 1 + p.2)) = some x →
      m.load p.1 (.ofNat (A 1 + p.2)) = some x := by
  obtain rfl := count_is (N := 3) (by decide +kernel) B run
  obtain ⟨who,o,ε,q,says,eb,_,e0,K,_⟩ := sweeps_ok T Y B flow_sweep run
  obtain ⟨first,fixed,same⟩ := q.first 1 (by decide)
  have there : who 1 + 1 ∈ regions 3 who :=
    mem_regions.2 (.inr (.inr (.inr ⟨who 1,by omega,fixed,rfl⟩)))
  have base : ε.base (who 1 + 1) = A 1 := by rw [eb,base_acct (by omega : who 1 < 32),← same]
  have room_ : 10328 ≤ room (who 1 + 1) := by
    unfold room aData growth
    split
    · omega
    · split <;> omega
  simp only [readsOld,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at says
  intro p hp x read
  have at_ : ε.at_ (who 1 + 1) p.2 = .ofNat (A 1 + p.2) :=
    congrArg (fun a => UInt64.ofNat (a + p.2)) base
  obtain ⟨bound,look⟩ := says.2 p hp
  have field := K.field there (Nat.le_trans bound room_) look (y := x) (by rw [e0,at_]; exact read)
  rw [at_] at field
  refine field.trans ?_
  show some ((ε.g0.load p.1 (ε.at_ (who 1 + 1) p.2)).getD 0) = _
  rw [e0,at_,read]
  rfl

theorem flow_committee (T : Tidy' S) (Y : SystemDoes S) (B : Began g₀ g c A L D l)
    (run : Settle.flows.eval S statements (n+1) d g = .ok m)
    {vn vf vq : UInt64} (sc : Settle.SoundCommittee g (A 1) vn vf vq) :
    Settle.SoundCommittee m (A 1) vn vf vq := by
  have kept := flow_reads_kept T Y B run
  exact ⟨kept (.b4,aData + vCommittee + 104) List.mem_cons_self vn sc.readN,
    kept (.b4,aData + vCommittee + 108) (List.mem_cons_of_mem _ List.mem_cons_self) vf sc.readF,
    kept (.b4,aData + vCommittee + 112) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) vq sc.readQ,
    sc.le64,sc.qLeN,sc.quorum⟩

#tooth tooth_freeze_changes_flag : guarded 1 vaultAllProt freeze = false := by decide +kernel
#tooth tooth_execution_write_rejected :
    guarded 1 vaultFreezeProt (.st .b8 (acct 0) (aData + vExecution) 1) = false := by decide +kernel

#assert_std_axioms flow_sweep flow_reads_kept flow_committee
  committee_of_bytes committee_preserved close_guarded check_guarded shown_guarded
  guarded_ok freeze_guarded freeze_preserves tooth_freeze_changes_flag
  tooth_execution_write_rejected
end SolanaLift.Vault.GuardScan
