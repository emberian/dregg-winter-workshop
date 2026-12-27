-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalCredit
import SolanaLift.SolanaSquared.MainnetEvalHashAgreement
import SolanaLift.Ran.TokenReplay

/-!
# Producing the owner-path inputs from the reached claim CPI

Recover the input of the single invocation from the course, including
the caller's synchronized accounts. Match the deployed file and check
the guards of the owner's TransferChecked path on those accounts. No
caller-supplied account images, trace or claimed output table are used.
The two code certificates can be reused across calls on one feature set.
-/

namespace SolanaLift.Ran.Credit
open Svm SolanaLift.Refine SolanaLift.Checked
open SolanaLift.Vault (sysInvoke)

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

private def deployedAt (env : ExecEnv) (t : TxnCtx) (ix : InstrInfo) (elf : ByteArray) : Bool :=
  match t.accounts[ix.programIdx]? with
  | none => false
  | some p =>
    if p.owner = Pubkey.bpfLoader then decide (p.data = elf)
    else match LoaderState.decode p.data with
      | some (.program pd) =>
        match env.executableAccount t pd with
        | some a =>
          match LoaderState.decode a.data with
          | some (.programData slot _) =>
            decide (p.owner = Pubkey.bpfLoaderUpgradeable ∧ a.owner = Pubkey.bpfLoaderUpgradeable ∧
              programdataMetadataSize ≤ a.data.size ∧ slot < env.slot ∧
              a.data.extract programdataMetadataSize a.data.size = elf)
          | _ => false
        | _ => false
      | _ => false

private theorem deployedAt_ok {env : ExecEnv} {t : TxnCtx} {ix : InstrInfo} {elf : ByteArray}
    (h : deployedAt env t ix elf = true) : Deployed env t ix elf := by
  unfold deployedAt at h
  split at h
  · cases h
  · rename_i p hp
    split at h
    · exact .v2 p hp (by assumption) (of_decide_eq_true h)
    · split at h
      · rename_i pd prog
        split at h
        · rename_i a data
          split at h
          · rename_i slot auth hmeta
            obtain ⟨op,oa,size,early,same⟩ := of_decide_eq_true h
            exact .v3 p a pd slot auth hp op prog data oa size hmeta early same
          · cases h
        · cases h
      · cases h

private def image (v : Nat → Word) (o : Nat) : Bool :=
  decide (1 ≤ (v o).toNat ∧ v (o+22) = 0#64 ∧ v (o+21) &&& 0xffffff0000000000#64 = 0#64 ∧
    ∀ i ∈ List.range 4, v (o+23+i) = Transfer.programWord i)

private theorem image_ok {v : Nat → Word} {o : Nat} (h : image v o = true) :
    Transfer.Image v o := by
  simp only [image,decide_eq_true_eq,List.mem_range] at h
  obtain ⟨live,data,tail,prog⟩ := h
  exact ⟨live,data,tail,prog⟩

private def accepts (v : Nat → Word) : Bool :=
  image v srcW && image v dstW && decide (
    1 ≤ (v amountW).toNat ∧ v authLenW ≠ 355#64 ∧
    (∀ i ∈ List.range 4, v (srcW + 1 + i) = v (dstW + 1 + i)) ∧
    (∀ i ∈ List.range 4, v (srcW + 5 + i) = v (authW + i)) ∧
    (∀ i ∈ List.range 4, v (mintW + 17 + i) = v (srcW + 1 + i)) ∧
    (v (srcW + 14) >>> 32) &&& 0xffff#64 = 1#64 ∧
    (v (dstW + 14) >>> 32) &&& 0xff#64 = 1#64 ∧
    v (srcW + 10) &&& 0xff#64 = 0#64 ∧
    (v (mintW + 6) >>> 32) &&& 0xff#64 = v decimalsW ∧
    (v (mintW + 6) >>> 40) &&& 0xff#64 = 1#64 ∧
    1 ≤ (v mintW).toNat ∧ v (mintW+12) = 0#64 ∧
    v (mintW+11) &&& 0xffffffffffff0000#64 = 0#64 ∧
    (∀ i ∈ List.range 4, v (mintW+13+i) = Transfer.programWord i) ∧
    (v amountW).toNat ≤ (v (srcW+9)).toNat)

private theorem accepts_ok {v : Nat → Word} (h : accepts v = true) : Accepts v := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.mem_range] at h
  obtain ⟨⟨src,dst⟩,pos,ordinary,mint,owner,key,ss,ds,del,dec,init,live,data,tail,prog,funds⟩ := h
  exact ⟨pos,ordinary,mint,owner,key,ss,ds,del,dec,init,image_ok src,⟨live,data,tail,prog⟩,
    image_ok dst,funds⟩

-- The last word of a 165-byte account and of an 82-byte mint is short.
-- Pad before calling the executable eight-byte reader.
private def pad (a : Account) : Account := {a with data := a.data ++ Bytes.zeros 8}

private def states (a : Nat → Account) (k : Nat → Pubkey) :=
  (List.range 83).map fun i =>
    if i < 31 then accountWord (k 0) (pad (a 0)) i
    else if i < 52 then Refine.mintWord (k 1) (pad (a 1)) (i-31)
    else accountWord (k 2) (pad (a 2)) (i-52)

private def argsOfIx (ix : InstrInfo) (k : Pubkey) (n : UInt64) : List Word :=
  [(Trjitt.Sbpf.readU64LE ix.data 1).toBitVec, (ix.data.get! 9).toUInt64.toBitVec,
    (Trjitt.Sbpf.readU64LE k.bytes 0).toBitVec, (Trjitt.Sbpf.readU64LE k.bytes 8).toBitVec,
    (Trjitt.Sbpf.readU64LE k.bytes 16).toBitVec, (Trjitt.Sbpf.readU64LE k.bytes 24).toBitVec,
    n.toBitVec]

private theorem state_at (a : Nat → Account) (k : Nat → Pubkey) (pub : List Word)
    (i : Nat) (hi : i < 83) :
    checkedView (states a k) pub i =
      if i < 31 then accountWord (k 0) (a 0) i
      else if i < 52 then Refine.mintWord (k 1) (a 1) (i-31)
      else accountWord (k 2) (a 2) (i-52) := by
  unfold checkedView states Transfer.at!
  rw [ite_eq_left hi,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi,
    Option.map_some,Option.getD_some]
  simp only [accountWord,Refine.mintWord,pad,read64_append_zeros]
  rfl

private def valid (t : TxnCtx) (ix : InstrInfo) (a : Nat → Account) (k : Nat → Pubkey) : Bool :=
  decide (ix.accounts.size = 4 ∧ ix.data.size = 10 ∧
    (∀ i, i < ix.accounts.size → Serialize.duplicateOf ix.accounts i (ix.accounts.getD i default) = none) ∧
    (∀ i, i < ix.accounts.size → t.accounts[idxOf ix i]? = some (a i)) ∧
    (∀ i, i < ix.accounts.size → t.keys[idxOf ix i]? = some (k i)) ∧
    (ix.accounts.getD 3 default).isSigner = true ∧ (a 3).data.size ≤ maxPermittedDataLength ∧
    (ix.accounts.getD 0 default).isWritable = true ∧ (ix.accounts.getD 2 default).isWritable = true ∧
    t.resizeDelta ≤ maxAccountDataAllocsPerTxn ∧ (a 3).lamports < 2^64 ∧
    (a 0).data.size = 165 ∧ (a 0).lamports < 2^64 ∧
    (a 1).data.size = 82 ∧ (a 1).lamports < 2^64 ∧
    (a 2).data.size = 165 ∧ (a 2).lamports < 2^64)

/-- All inputs to the certified owner path, read from the synchronized table.
Reject unsupported layouts before reading the instruction and account bytes. -/
private def eligible (c : Course) (elf : ByteArray) (t : TxnCtx) (ix : InstrInfo) (cu : Nat) : Bool :=
  let a := fun j => t.accounts.getD (idxOf ix j) default
  let k := fun j => t.keys.getD (idxOf ix j) Pubkey.systemProgram
  if valid t ix a k then
    decide (t.programKey? ix = some Pubkey.tokenProgram ∧ ix.data.get! 0 = 12 ∧
      t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none ∧ c.n ≠ 0 ∧ cu < 2^63 ∧
      heapCost c.env.heapSize + 105 ≤ cu ∧
      loadLE (a 2).data 64 8 + loadLE ix.data 1 8 < 2^64) &&
    (t.push ix).isOk && deployedAt c.env t ix elf &&
    accepts (given (states a k) (argsOfIx ix (k 3) (.ofNat (a 3).data.size)))
  else false

variable {c : Course} {elf : ByteArray}

private theorem eligible_ok {t : TxnCtx} {ix : InstrInfo} {cu : Nat}
    (rc : RuntimeCertificate c.env.features elf)
    (tc : Trjitt.Decompile.SplToken.CheckedCertificate elf)
    (h : eligible c elf t ix cu = true) : OwnerInput c t ix cu := by
  let a := fun j => t.accounts.getD (idxOf ix j) default
  let k := fun j => t.keys.getD (idxOf ix j) Pubkey.systemProgram
  let n := UInt64.ofNat (a 3).data.size
  let s := states a k
  let x := argsOfIx ix (k 3) n
  unfold eligible at h
  dsimp only at h
  split at h
  · rename_i valid'
    have valid' : valid t ix a k = true := valid'
    obtain ⟨count,size,fresh,accts,keys,sign,short,w0,w2,growth,l3,d0,l0,d1,l1,d2,l2⟩ :=
      of_decide_eq_true valid'
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_,tag,noSys,nz,low,units,_⟩,push⟩,dep⟩,ok⟩ := h
    cases ep : t.push ix with
    | error => rw [ep] at push; cases push
    | ok t₁ =>
      refine ⟨elf,s,x,a,k,n,t₁,c.n-1,⟨rc⟩,⟨tc⟩,deployedAt_ok dep,by simp [s,states],rfl,
        accepts_ok ok,?_,accountWords_of ?_ d0 l0,mintWords_of ?_ d1 l1,accountWords_of ?_ d2 l2,
        ⟨w0,w2,rfl,growth,l3⟩,ep,noSys,by omega,low,units⟩
      · refine ⟨count,fresh,accts,keys,sign,short,rfl,rfl,?_,by omega,by omega,tag,rfl,rfl⟩
        intro i hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
      · intro i hi
        rw [state_at _ _ _ _ (by omega),ite_eq_left (by omega),Nat.zero_add]
      · intro i hi
        rw [state_at _ _ _ _ (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
          show 31+i-31=i by omega]
      · intro i hi
        rw [state_at _ _ _ _ (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
          show 52+i-52=i by omega]
  · cases h

private def invocations (c : Course) :=
  Token.sites c.rp.program c.handler (c.start.cu + 1) c.start c.ctx

/-- Require exactly one C invocation and check that invocation. An empty
trace, a failed decode or a different program all fail the check. -/
def ownerInputs (c : Course) (elf : ByteArray) : Bool :=
  match invocations c with
  | [(s,e)] =>
    match request c s e with
    | none => false
    | some q => eligible c elf q.table q.callee q.units
  | _ => false

private theorem eligible_at (o : c.Older) (cl : c.Clean) (hash : c.Hashed)
    (check : ownerInputs c elf = true) {s e ix t cu}
    (reached : c.Comes sysInvoke s e) (ask : c.Asks s e ix t cu) :
    eligible c elf t ix cu = true := by
  have mem : (s,e) ∈ invocations c := (Token.sites_iff ..).mpr reached
  have flat : Cpi.flatRegions e.regions = true := by
    obtain ⟨_,_,he⟩ := (at_call o cl hash reached).sees
    rw [he]; exact (places o cl).2.2
  obtain ⟨cas,_,_,_,asked,given,rfl,rfl⟩ := ask
  have pl : Layout.pulled { vm := s, ctx := e, memCfg := c.rp.program.memCfg } = seen c s e := by
    unfold Layout.pulled seen; dsimp only; rw [Cpi.pull_flat flat]
  rw [pl] at asked
  unfold ownerInputs at check
  split at check
  · rename_i a b one
    rw [one] at mem
    cases List.mem_singleton.mp mem
    simp only [request,asked,given] at check
    exact check
  · cases check

theorem ownerCalls_of_inputs (o : c.Older) (cl : c.Clean) (hash : c.Hashed)
    (rc : RuntimeCertificate c.env.features elf)
    (tc : Trjitt.Decompile.SplToken.CheckedCertificate elf)
    (check : ownerInputs c elf = true) : OwnerCalls c := by
  intro s e ix t cu reached ask _ _ _
  exact eligible_ok rc tc (eligible_at o cl hash check reached ask)

private theorem room_at {t : TxnCtx} {ix : InstrInfo} {cu : Nat}
    (h : eligible c elf t ix cu = true) {a : Account} (ha : t.accounts[idxOf ix 2]? = some a) :
    a.data.size = 165 ∧ loadLE a.data 64 8 + loadLE ix.data 1 8 < 2^64 := by
  unfold eligible at h
  dsimp only at h
  split at h
  · rename_i valid'
    unfold valid at valid'
    simp only [Bool.and_eq_true,decide_eq_true_eq,Array.getD_eq_getD_getElem?,ha,
      Option.getD_some] at valid' h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sz,_⟩ := valid'
    obtain ⟨⟨⟨⟨_,_,_,_,_,_,room⟩,_⟩,_⟩,_⟩ := h
    exact ⟨sz,room⟩
  · cases h

open SolanaLift.Vault SolanaLift.Vault.Clean SolanaLift.Vault.Clean.Credit in
/-- This bound is checked on the input to the *same* callee, then
transported back to the destination in the original claim. -/
theorem room_of_inputs (o : c.Older) (cl : c.Clean) (care : c.Careful)
    (check : ownerInputs c elf = true) {g m a b A x}
    (h : Charge c.runtime g m A x a b) :
    tokensOf g (A 2) + x.amount.toNat < 2^64 := by
  obtain ⟨ci,ix,t,v,I,M,M',r⟩ := h.site.ready o cl care
  obtain ⟨cu,_,_,s,e,reached,ask⟩ := r.out
  have valid := eligible_at o cl care.hashed check reached ask
  obtain ⟨_,_,_,y,hy,ag,_⟩ := r.given_ 2 (by decide) ⟨2,by decide,rfl,rfl⟩
  obtain ⟨size,room⟩ := room_at valid (a := y) (by rw [r.is.2.idx 2 (by decide)]; exact hy)
  obtain ⟨_,⟨d,hd,ptr⟩,len,small,_⟩ := r.words
  have sz : ci.data.size = 10 := of_word (h.site.len _ len) small
  have amt := data_word r (Has.at hd (h.site.data _ ptr)) h.site.amount (by omega)
  have read : wd g (A 2 + (aData + tkAmount)) = some (.ofNat (loadLE y.data 64 8)) := by
    rw [← h.before _ (by decide),r.before,← Nat.add_assoc]
    exact ag.data.1.word r.one (k := 64) (by omega)
  unfold tokensOf
  rw [AccountScan.num_of read, lit_toNat (loadLE8_lt _ _)]
  rw [amt] at room
  exact room

/-- A single executable guard also checks both loader and bytecode
certificates. The two-stage form above lets callers cache them. -/
def ownerCheck (c : Course) (elf : ByteArray) : Bool :=
  (certifyRuntime c.env.features elf).isOk &&
    (Trjitt.Decompile.SplToken.certifyChecked elf).isOk && ownerInputs c elf

theorem ownerCalls_of_check (o : c.Older) (cl : c.Clean) (hash : c.Hashed)
    (h : ownerCheck c elf = true) : OwnerCalls c := by
  simp only [ownerCheck,Bool.and_eq_true] at h
  obtain ⟨⟨a,b⟩,inputs⟩ := h
  cases rc : certifyRuntime c.env.features elf with
  | error => rw [rc] at a; cases a
  | ok cert =>
    cases tc : Trjitt.Decompile.SplToken.certifyChecked elf with
    | error => rw [tc] at b; cases b
    | ok tok => exact ownerCalls_of_inputs o cl hash cert tok inputs

#assert_std_axioms ownerCalls_of_inputs ownerCalls_of_check
end SolanaLift.Ran.Credit

namespace SolanaLift.SolanaSquared.Whole
open SolanaLift.Vault SolanaLift.Vault.Clean SolanaLift.Vault.Clean.Credit
open SolanaLift.Vault.Clean.ClaimPath
open SolanaLift.Ran.Credit (ownerCheck ownerCalls_of_check room_of_inputs Reached)
open PanZk.Zkvm.SolanaSquared.Book (keccakF24)
open Dsig.LastProof.Ext

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A checked claim of a logged vault event. The account walk and opcode
identify the invocation. The checker consumes the course and token file.
In particular no separate no-wrap, callee effect, oracle for the path
hashes, or recipient-account postcondition is an input. -/
theorem CleanAssumes.checked_credit {ι M : Type} {d : Deployment Ext ι M}
    {x : Ran.Event} {elf : ByteArray} (a : CleanAssumes d) (hx : x ∈ d.history)
    (op : WalkedOpcode x.past opClaimExit) (cert : ownerCheck x.course elf = true) :
    ∃ g m n A L D l, Began x.past.input g n A L D l ∧
      Turn d.setup.day x.course.runtime d.setup.keccak d.setup.program d.setup.vaults
        d.setup.asked x.past.before x.past.after g m n A D l ∧
      Dispatched x.course.runtime g m opClaimExit ∧
      ExitPath.Verified keccakF24 (keyOf_ g A 0) (dgOf g (.ofNat (A 1 + (aData + obMerkleRoot))))
        (count g (A 1)) (index g D) (shown g D) (sibling g D) ∧
      (Classic g A → DirectToken (shown g D) →
        let k := Ran.keyOfDg (keyOf_ g A 2)
        n = 8 ∧ Destination g A (shown g D) ∧ Reached x.course (shown g D) ∧
        TokenCredit (Ran.look x.course.table x.bank k) (Ran.look x.course.done.txn x.bank k)
          (shown g D) ∧
        ∀ {H v es acts}, PaidAt H g D v es acts → TokenAt H g m A D v es acts) := by
  have hr : x.past ∈ d.setup.runs := List.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨g,m,n,A,L,D,l,B,turn,r,paid,_⟩ := a.claim_credit hx op
  have T : AccountScan.Calls x.course.runtime := a.calls hr
  have v := r.claim_vault T.tidy.tidy B
  have path := (claim_verified_svm T B v r).1
  refine ⟨g,m,n,A,L,D,l,B,turn,r,path,?_⟩
  intro classic kind
  obtain ⟨fc,tk,ok⟩ := a.happened.custody_course a.emitted
    (fun e => a.program_ ((congrArg Ran.dgK e).trans Ran.dgK_zero))
    (fun h => h a.instructions) x hx
  obtain ⟨_,_,_,site⟩ := claim_site T B v r classic kind.direct kind.value kind.token kind.positive
  have own : Ran.Credit.OwnerCalls x.course := ownerCalls_of_check fc.older fc.clean fc.hashed cert
  have enough := room_of_inputs (elf := elf) fc.older fc.clean (Ran.clean_careful fc tk ok)
    (Bool.and_eq_true_iff.mp cert).2 site
  obtain ⟨eight,dest,reach,credit⟩ := paid classic kind
  exact ⟨eight,dest,reach,credit own enough⟩

#assert_std_axioms CleanAssumes.checked_credit
end SolanaLift.SolanaSquared.Whole
