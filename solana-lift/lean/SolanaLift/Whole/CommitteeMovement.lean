-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.CertifiedHeader

/-!
# From the header of a committee settlement to its after-state

The symbolic trace of SETTLE names the source of all four words written
at vState. Reading the same account through the after-world identifies
the root of every matching port. Coverage by such runs is an external
condition. The entries-only and history-ring branches need separate evidence.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.Settle
open SolanaLift.Vault.Kit SolanaLift.Vault.Life SolanaLift.Vault.Crossing
open PanZk.Zkvm.SolanaSquared.Book (Dg Port)
open PanZk.Zkvm.Samasika (Block)
open PanZk.Zkvm.Samasika.Finality (Statement behind)
open Dsig.Piop
set_option autoImplicit false

/-- Any port read on the output side of the handler has the post-state
named in this input header. No uniqueness of the book representation is needed. -/
theorem root_written_by_settle {S : Runtime} {g0 g g' : GuestMem} {c n D l rent : Nat}
    {A L : Nat → Nat} {P : Port}
    (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (W : Whole g D l)
    (len : headerLen < l) (r : settle.eval S statements (n + 1) 1 g = .ok g')
    (port : Held P rent g' (A 1)) :
    P.v.root = dgOf g (.ofNat (D + hPost)) := by
  obtain ⟨who,o,ε,_,_,_,rfl,says,_,_,_,eb,_,e0,H,_⟩ := settle_ran T Y B r
  simp only [says8, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at says
  obtain ⟨_,e,_,_,says⟩ := says
  simp only [settledSays, Bool.and_eq_true, decide_eq_true_eq] at says
  have w1 : who 1 = 1 := says.1.1.1.1.1.1.1.2
  have ports := says.1.1.1.1.2
  simp only [Settle.portSays, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4),
    List.mem_range] at ports
  have writes := ports.1.1.1.1.1.1.2
  have p1 := placeIn (Ks := K8) (who := who) B e0 eb (j := 1) (by decide) (by decide) w1
  obtain ⟨x,read,root⟩ := port.root
  rw [← root]
  symm
  apply dgOf_load B.flat
  intro j hj
  have out : dw g' (A 1) (vState + 8 * j) = some ((Settle.hd (hPost + 8 * j)).val ε) :=
    p1.word W B H (by have : vState = 286 := rfl; have : aData = 88 := rfl; omega) (writes j hj)
  rw [← Option.some.inj (out.symm.trans (read j hj)), ofNat_add, Nat.add_assoc]
  have := B.walked.low
  have := B.walked.high
  have i0 : input = 17179869184 := rfl
  have h0 : hPost = 99 := rfl
  have h1 : headerLen = 442 := rfl
  obtain ⟨y,hy⟩ := W.input
  obtain ⟨z,hz⟩ := load_below B.flat (q := D + l + 24) hy (by omega)
    (w := .b8) (p := D + (hPost + 8*j)) (by simp only [size]; omega) (.inl (by omega))
  have atD : ε.at_ rData (hPost + 8*j) = .ofNat (D + (hPost + 8*j)) :=
    congrArg (fun a => UInt64.ofNat (a + (hPost + 8*j))) (by rw [eb]; rfl)
  show g.load .b8 _ = some ((ε.g0.load .b8 (ε.at_ rData (hPost + 8*j))).getD 0)
  rw [atD, e0, hz]
  rfl

variable {E ι M : Type} [LawfulIntegralDomain E] [DecidableEq E] {s : Setup E ι M}

/-- A recorded committee call for this vault, with the signature
interpretation and stake assumptions for that call. The predicate is
independent of any choice of port or after-root. -/
def Setup.CommitteeCall (s : Setup E ι M) (r : Past_) : Prop :=
  ∃ g g' A L D l n Vs vn vf vq prior seat unit,
    Tidy' r.runtime ∧ SystemDoes r.runtime ∧ Hashes r.runtime s.keccak ∧
    Walks r.runtime r.input g ∧ Began r.input g 8 A L D l ∧
    (at_ tagAt).val g = some (.ofNat opSettle) ∧
    settle.eval r.runtime statements (n + 1) 1 g = .ok g' ∧
    Turn s.day r.runtime s.keccak s.program Vs s.asked r.before r.after g g' 8 A D l ∧
    keyOf_ g A 1 = s.vault ∧
    g.load .b1 (.ofNat (A 1 + (aData + vEntries))) ≠ some 1 ∧
    SoundCommittee g (A 1) vn vf vq ∧ s.net.Final prior ∧
    s.stateOf (s.producers (dgOf g (.ofNat (D + hPost)))).run.cert =
      dgOf g (.ofNat (D + hPost)) ∧
    s.HeaderVotes g (A 5) (D + (2 + headerLen)) D seat prior ∧
    (∀ j, j < vn.toNat → unit ≤ behind (s.net.table prior).stake (s.net.table prior).voters seat j) ∧
    2 * (s.net.table prior).total < 3 * (vq.toNat * unit)

theorem Setup.CommitteeCall.certified {r : Past_} {P P' : Port}
    (call : s.CommitteeCall r) (took : s.Took r P P') : s.Certified P'.v.root := by
  obtain ⟨g,g',A,L,D,l,n,Vs,vn,vf,vq,prior,seat,unit,T,Y,H,_,B,_,run,turn,key,active,sc,
    previous,state,votes,floor_,threshold⟩ := call
  obtain ⟨_,_,_,_,_,_,_,after,_⟩ := took
  have held := after.held
  have atVault := turn.after 1 (by decide)
  rw [key] at atVault
  rw [atVault] at held
  obtain ⟨_,len,_⟩ := settle_extract (Q := s.asked) T Y H B turn.whole run
  obtain ⟨chk,_,cert⟩ := s.certified_of_committee_settlement T Y H B turn.whole run active sc
    previous state votes floor_ threshold
  rw [root_written_by_settle T Y B turn.whole len run held, ← chk.post]
  exact cert

/-- The certified field of Grants for a deployment with committee coverage
of every movement outside the existing failure cases. -/
theorem Setup.certified_of_committee_calls
    (coverage : ∀ r ∈ s.runs, ∀ P P', s.Took r P P' → Moved P.v P'.v → Broke s ∨ s.CommitteeCall r) :
    ∀ r ∈ s.runs, ∀ P P', s.Took r P P' → Moved P.v P'.v → Broke s ∨ s.Certified P'.v.root := by
  intro r mem P P' took moved
  exact (coverage r mem P P' took moved).imp_right fun call => call.certified took

#assert_std_axioms root_written_by_settle Setup.CommitteeCall.certified Setup.certified_of_committee_calls
end SolanaLift.SolanaSquared.Whole
