-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.PresentedHistory
import SolanaLift.Whole.IndexedHistory

/-!
# The inputs to a recorded settlement

Dispatch locates the instruction and proves the terminal memory for SETTLE.
A transaction observer authenticates local Ed25519 records as key/message
pairs. The network supplies the interpretation of a signed header, the
prior chain and the stake behind each seat. No assumption counts votes.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.Kit
open SolanaLift.Vault.Settle SolanaLift.Vault.Life SolanaLift.Vault.Crossing
open SolanaLift.Vault.Stakers (Ed25519At entryWord)
open PanZk.Zkvm.SolanaSquared.Book (Dg Port)
open PanZk.Zkvm.Samasika (Block)
open PanZk.Zkvm.Samasika.Finality (Statement behind)
open Dsig.Piop

set_option autoImplicit false
variable {E ι M : Type} [LawfulIntegralDomain E] [DecidableEq E] {s : Setup E ι M}
  {r : Past_} {g g' : GuestMem} {A : Nat → Nat} {D l : Nat}

omit [DecidableEq E] in
/-- Recover the account walk, the instruction selected in the input and
the run on that layout. The turn given by the runtime is about the final
machine memory. The symbolic trace proves it is the handler's output. -/
theorem Setup.settle_dispatch (built : build = .ok s.file)
    {h : SyscallHandler} {vm v : VmState} {k : Nat}
    (host : Host s.day r.runtime s.keccak s.program h r.slot)
    (input : vm.mem = r.input) (entry : Entry vm) (flat : Flat vm.mem)
    (run : Accepts s.file.prog h k vm v)
    (turn : ∀ {m : GuestMem} {c D l : Nat} {A L : Nat → Nat},
      Walks r.runtime r.input m → Began r.input m c A L D l →
      Turn s.day r.runtime s.keccak s.program s.vaults s.asked r.before r.after m v.mem c A D l) :
    ∃ g c A L D l, Began r.input g c A L D l ∧ InputOpcode r.runtime r.input g D l ∧
      (r.input.load .b1 (.ofNat D) = some (.ofNat opSettle) →
        SystemDoes r.runtime ∧ CheckCall s.keccak r opSettle settle g v.mem A D l ∧
        Turn s.day r.runtime s.keccak s.program s.vaults s.asked r.before r.after g v.mem 8 A D l) := by
  obtain ⟨m,c,a,b,d,len,B,op,runs⟩ := vault_ran built host.answers entry flat run
  rw [input] at B op runs
  refine ⟨m,c,a,b,d,len,B,op,fun tag => ?_⟩
  obtain ⟨n,out,ran,fin⟩ := runs _ settle (by simp only [handlers, List.mem_cons, true_or, or_true]) tag
  obtain ⟨i,m0,acc,_,_,read,kept⟩ := op.walk
  have walked : Walks r.runtime r.input m :=
    ⟨i,m0,_,acc,read.trans tag,kept,op.tag.trans tag⟩
  obtain ⟨who,o,ε,_,_,_,rfl,says,_,_,_,_,_,start,H,_⟩ := settle_ran host.tidy host.system B ran
  simp only [says8, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at says
  obtain ⟨_,_,_,_,says⟩ := says
  simp only [settledSays, Bool.and_eq_true, decide_eq_true_eq] at says
  have ports := says.1.1.1.1.2
  simp only [Settle.portSays, Bool.and_eq_true] at ports
  have same : TagSame m out := tag_run (o := o.at_) H (mem_regionsOf.2 (.inl rfl)) start ports.1.1.2
  have end_ := fin ((at_val out tagAt).trans
    (same _ ((at_val m tagAt).symm.trans (op.tag.trans tag))))
  have tn := turn walked B
  exact ⟨host.system, ⟨host.tidy,host.hashes,walked,⟨8,b,B⟩,tn.whole,
    op.tag.trans tag,n,by rw [end_]; exact ran⟩,tn⟩

omit [DecidableEq E] in
/-- The successful VM run, including flatness and its terminal memory,
comes from the program life. Membership determines which input to walk.
Whether this run is a SETTLE is read from the original instruction. -/
theorem Setup.dispatch_of_member (built : build = .ok s.file)
    {runs : List Past_} {now : Nat} {world : World}
    (life : Life s.day s.keccak s.asked s.program s.vaults s.file runs now world)
    (mem : r ∈ runs) :
    ∃ g m c A L D l, Began r.input g c A L D l ∧ InputOpcode r.runtime r.input g D l ∧
      (r.input.load .b1 (.ofNat D) = some (.ofNat opSettle) →
        SystemDoes r.runtime ∧ CheckCall s.keccak r opSettle settle g m A D l ∧
        Turn s.day r.runtime s.keccak s.program s.vaults s.asked r.before r.after g m 8 A D l) := by
  induction life with
  | deployed => cases mem
  | other _ _ _ _ _ _ ih => exact ih mem
  | @ran _ _ now _ w w' rt _ vm v _ _ host entry flat run turn _ ih =>
    rcases List.mem_cons.mp mem with eq | earlier
    · subst r
      obtain ⟨m,c,A,L,D,l,B,op,actual⟩ :=
        s.settle_dispatch (r := ⟨w,w',now,rt,vm.mem⟩) built host rfl entry flat run turn
      exact ⟨m,v.mem,c,A,L,D,l,B,op,actual⟩
    · exact ih earlier

/-- Decode the data pointer from the two sysvar offsets. Only an actual
successful Ed25519 lookup will be used to interpret these total reads. -/
def signatureData (g : GuestMem) (sys ix : Nat) : Nat :=
  let x := ((g.load .b2 (.ofNat (sys + aData + 2 * ix + 2))).getD 0).toNat
  let y := ((g.load .b2 (.ofNat (sys + aData + x))).getD 0).toNat
  sys + aData + x + 2 + 33 * y + 34

def headerSignatures (g : GuestMem) (sys D : Nat) : Nat :=
  signatureData g sys ((g.load .b1 (.ofNat (D + (1 + headerLen)))).getD 0).toNat

theorem signature_location {sys ix w len N : Nat}
    (index : g.load .b1 (.ofNat (D + (1 + headerLen))) = some (.ofNat ix))
    (ed : Ed25519At g sys ix w len N) :
    headerSignatures g sys D = w ∧ ((g.load .b1 (.ofNat w)).getD 0).toNat = N := by
  obtain ⟨num,_,lt⟩ := ed.within
  obtain ⟨x,y,hx,hy,_,_,hw,_⟩ := ed.entry
  constructor
  · simp only [headerSignatures, index, Option.getD_some, lit_toNat (Nat.lt_trans lt num.toNat_lt),
      signatureData, hx, hy]
    exact hw.symm
  · rw [ed.count.1, Option.getD_some, lit_toNat (by have := ed.count.2.1; omega)]

/-- The observer's verification result for local entries of one instruction.
It is independent of the network, roster, header digest and signed chain. -/
def verifiedRecords (valid : Dg → List UInt8 → Prop) (g : GuestMem) (w : Nat) : Prop :=
  ∀ e, e < ((g.load .b1 (.ofNat w)).getD 0).toNat →
    let p := w + 2 + 14 * e
    entryWord g p 1 = 0xffff → entryWord g p 3 = 0xffff → entryWord g p 6 = 0xffff →
    valid (dgOf g (.ofNat (w + entryWord g p 2)))
      (bytesAt g (.ofNat (w + entryWord g p 4)) (entryWord g p 5))

/-- A successful transaction's verified key/message log covers each local
entry decoded from the instruction selected by the raw input. -/
theorem verifiedRecords_of_log {valid : Dg → List UInt8 → Prop} {w : Nat}
    {log : List (Dg × List UInt8)}
    (recorded : ∀ e, e < ((g.load .b1 (.ofNat w)).getD 0).toNat →
      let p := w + 2 + 14 * e
      [1,3,6].all (fun j => entryWord g p j == 0xffff) = true →
      (dgOf g (.ofNat (w + entryWord g p 2)),
        bytesAt g (.ofNat (w + entryWord g p 4)) (entryWord g p 5)) ∈ log)
    (verified : ∀ pair ∈ log, valid pair.1 pair.2) : verifiedRecords valid g w := by
  intro e he p a b c
  exact verified _ (recorded e he (by
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq]
    exact ⟨a,b,c,trivial⟩))

/-- Each local signature match preserves both the checked key and
the complete message, including its length. -/
theorem verified_entry {valid : Dg → List UInt8 → Prop} {sys ix w len N e addr : Nat}
    {msg : List UInt8} (auth : verifiedRecords valid g (headerSignatures g sys D))
    (index : g.load .b1 (.ofNat (D + (1 + headerLen))) = some (.ofNat ix))
    (ed : Ed25519At g sys ix w len N) (he : e < N)
    (sig : CommitteeSigned g w len (w + 2 + 14*e) addr msg) :
    valid (dgOf g (.ofNat addr)) msg := by
  obtain ⟨loc,cnt⟩ := signature_location index ed
  rw [loc] at auth
  have signed := auth e (cnt.symm ▸ he) sig.here.1 sig.here.2.1 sig.here.2.2
  rwa [sig.key, sig.long, sig.said] at signed

/-- The actual committee branch cannot be authenticated by an observer
who saw no verified signature on the header message. -/
#tooth tooth_missing_header_signature :
    ∀ {K : List UInt8 → Nat → UInt64} {valid : Dg → List UInt8 → Prop} {vn vf vq : UInt64},
      CheckCall K r opSettle settle g g' A D l → SystemDoes r.runtime →
      g.load .b1 (.ofNat (A 1 + (aData + vEntries))) ≠ some 1 →
      SoundCommittee g (A 1) vn vf vq →
      (∀ key, ¬ valid key (tagB "SSQCERT1" ++ dgB (headerDigest K g D))) →
      ¬ verifiedRecords valid g (headerSignatures g (A 5) D) := by
  intro K valid vn vf vq call sys active sc absent auth
  obtain ⟨_,_,B⟩ := call.began
  obtain ⟨_,ran⟩ := call.ran
  obtain ⟨_,_,_,v⟩ := settle_committee (Q := fun _ _ => True) call.tidy sys call.hash B call.whole ran active sc
  obtain ⟨_,_,_,_,index,ed,seats,_,many,each⟩ := v.ed
  have pos := Nat.lt_of_lt_of_le sc.q_pos many
  obtain ⟨_,e,he,sig⟩ := each seats[0] (List.getElem_mem pos)
  exact absent _ (verified_entry auth index ed he sig)

omit [DecidableEq E] in
theorem Setup.headerVotes_of_verified {sys holders : Nat} {prior : Statement Block}
    {valid : Dg → List UInt8 → Prop} {keys : ι → Dg} {seat : ι → Nat}
    (auth : verifiedRecords valid g (headerSignatures g sys D))
    (roster : ∀ i ∈ (s.net.table prior).voters,
      dgOf g (.ofNat (holders + 32 * seat i)) = keys i)
    (policy : ∀ i ∈ (s.net.table prior).voters,
      valid (keys i) (tagB "SSQCERT1" ++ dgB (headerDigest s.keccak g D)) →
      s.net.signs i ((s.producers (dgOf g (.ofNat (D + hPost)))).run.cert :: prior)) :
    s.HeaderVotes g sys holders D seat prior := by
  intro ix w len N index ed e he i hi sig
  have signed := verified_entry auth index ed he sig
  rw [roster i hi] at signed
  exact policy i hi signed

private def beforeNumbers := handOff.list.take 11

private theorem prefix_kept : inLater (.all beforeNumbers) = true := by decide +kernel

/-- A successful handoff checks the new n, f and q on its instruction
bytes before writing the committee body. The history must identify the
three words still in the vault with that handoff. -/
theorem committee_of_handoff {S : Runtime} {g₀ b b' : GuestMem}
    {C L : Nat → Nat} {c d n off len vault : Nat}
    (T : Tidy S) (B : Began g₀ b c C L off len)
    (ran : handOff.eval S statements (n+1) d b = .ok b')
    (kept : ∀ j ∈ [104,108,112],
      g.load .b4 (.ofNat (vault + (aData + vCommittee + j))) =
      b.load .b4 (.ofNat (off + (1 + j)))) :
    ∃ vn vf vq, SoundCommittee g vault vn vf vq := by
  obtain ⟨m,pre,post⟩ := all_split (a := beforeNumbers) (b := handOff.list.drop 11) rfl rfl ran
  have frame := inLater_keeps T prefix_kept B.flat pre
  have ptr : ixd.val m = some (.ofNat off) :=
    (at_val m dataAt).trans (later_wk B.flat frame (by decide) B.walked.data)
  obtain ⟨z,nums,_⟩ := all_ok post
  obtain ⟨_,vn,vf,vq,nr,fr,qr,bound,le,lt⟩ :=
    soundNumbers_ok (r := 575) (o := 1) (none_ := []) frame.flat ptr (by decide)
      (fun _ h => by cases h) nums
  have same (j : Nat) (hj : j ∈ [104,108,112]) :
      g.load .b4 (.ofNat (vault + (aData + vCommittee + j))) =
      m.load .b4 (.ofNat (off + (1 + j))) := by
    have low := B.walked.low
    have high := B.walked.high
    have small : j ≤ 112 := by simp at hj; omega
    exact (kept j hj).trans (later_input_load B.flat frame (by omega) .b4).symm
  exact ⟨vn,vf,vq,(same 104 (by simp)).trans nr,(same 108 (by simp)).trans fr,
    (same 112 (by simp)).trans qr,bound,le,lt⟩

theorem Setup.committee_of_inputs
    (call : CheckCall s.keccak r opSettle settle g g' A D l) (system : SystemDoes r.runtime)
    (turn : Turn s.day r.runtime s.keccak s.program s.vaults s.asked r.before r.after g g' 8 A D l)
    (key : keyOf_ g A 1 = s.vault)
    (active : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) ≠ some 1)
    {vn vf vq : UInt64} (sc : SoundCommittee g (A 1) vn vf vq)
    {prior : Statement Block} {seat : ι → Nat} {unit : Nat}
    (previous : s.net.Final prior)
    (state : s.stateOf (s.producers (dgOf g (.ofNat (D + hPost)))).run.cert =
      dgOf g (.ofNat (D + hPost)))
    {valid : Dg → List UInt8 → Prop} {keys : ι → Dg}
    (auth : verifiedRecords valid g (headerSignatures g (A 5) D))
    (roster : ∀ i ∈ (s.net.table prior).voters,
      dgOf g (.ofNat (D + (2 + headerLen) + 32 * seat i)) = keys i)
    (policy : ∀ i ∈ (s.net.table prior).voters,
      valid (keys i) (tagB "SSQCERT1" ++ dgB (headerDigest s.keccak g D)) →
      s.net.signs i ((s.producers (dgOf g (.ofNat (D + hPost)))).run.cert :: prior))
    (floor_ : ∀ j, j < vn.toNat → unit ≤
      behind (s.net.table prior).stake (s.net.table prior).voters seat j)
    (threshold : 2 * (s.net.table prior).total < 3 * (vq.toNat * unit)) : s.CommitteeCall r := by
  obtain ⟨c,L,B⟩ := call.began
  obtain ⟨n,run⟩ := call.ran
  obtain rfl := settle_requires_eight call.tidy system B run
  exact ⟨g,g',A,L,D,l,n,s.vaults,vn,vf,vq,prior,seat,unit,call.tidy,system,call.hash,call.walked,
    B,call.tag,run,turn,key,active,sc,previous,state,s.headerVotes_of_verified auth roster policy,
    floor_,threshold⟩

#assert_std_axioms Setup.settle_dispatch Setup.dispatch_of_member signature_location verifiedRecords_of_log
  verified_entry tooth_missing_header_signature Setup.headerVotes_of_verified
  committee_of_handoff Setup.committee_of_inputs

end SolanaLift.SolanaSquared.Whole
