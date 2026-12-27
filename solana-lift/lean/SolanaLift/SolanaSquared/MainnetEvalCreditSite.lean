-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeNamed
import SolanaLift.SolanaSquared.MainnetEvalCreditClose

/-!
# From the SPL arm of the emitted claim to the actual invocation

Identify the classic program from the caller's account key. Reassemble
only successful pieces of the handler, so the account scan can follow the
definite program choice through the two conditional invocations.
-/

namespace SolanaLift.Ran.Credit
open Trjitt SolanaLift.Asm SolanaLift.Vault
open PanZk.Zkvm.SolanaSquared.Book (ExitV3)

set_option autoImplicit false

def position : Nat → Nat
  | 0 => 4   -- reserve
  | 1 => 5   -- mint
  | 2 => 2   -- destination
  | _ => 0   -- vault authority

def writable (i : Nat) := decide (i = 0 ∨ i = 2)

def args : List UInt64 := [.ofNat ixAt, .ofNat infosAt, 4, .ofNat signersAt, 1]

/-- A successful invocation with the account pointers, program and data of
the classic transfer. The read obligations are consumed by the SVM decoder. -/
structure Site (S : Vault.Runtime) (g g' : Sbpf.GuestMem) (A : Nat → Nat) (x : ExitV3) : Prop where
  points : Points g ixAt infosAt metasAt 4 (fun i => A (position i)) writable
  program : Says g .b8 ixAt (.ofNat tokenAt)
  key : ∀ j, j < 4 → Says g .b8 (tokenAt + 8*j) (Life.tokenKey.getD j 0)
  data : Says g .b8 (ixAt + 24) (.ofNat ixData)
  len : Says g .b8 (ixAt + 32) 10
  tag : Says g .b1 ixData 12
  amount : Says g .b8 (ixData + 1) ⟨x.amount⟩
  decimals : Says g .b1 (ixData + 9) ⟨x.decimals⟩
  ran : S sysInvoke args g = some (0, g')

end SolanaLift.Ran.Credit

namespace SolanaLift.Vault.Clean.Credit
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit AccountScan ClaimPath
open PanZk.Zkvm.SolanaSquared.Book (Dg ExitV3 settlerSentinel)
open SolanaLift.Ran.Credit (Site position writable)

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {S : Runtime} {n c D l : Nat} {g₀ g u m z : GuestMem} {A L : Nat → Nat}

/-- This key selects the program. The receipt does not itself specify a
program ID. -/
def Classic (g : GuestMem) (A : Nat → Nat) : Prop :=
  dgOf g (.ofNat (A 6 + aKey)) = Ran.dgK Svm.Pubkey.tokenProgram

private def moves := Stm.all [
  put cPreBal (w8 (at_ cReserve) (aData + tkAmount)),
  must 446 (le (at_ cAmount) (at_ cPreBal)),
  transferChecked (at_ cReserve) (at_ cMintAcct) (at_ cDest) (at_ cVault)
    (at_ cAmount) (at_ cDecimals) true,
  put cPostBal (w8 (at_ cReserve) (aData + tkAmount)),
  must 447 (le (at_ cPostBal) (at_ cPreBal)),
  must 447 (eq (at_ cPreBal - at_ cPostBal) (at_ cAmount))]

private def start := spl.list.take 6
private def guards := (spl.list.drop 7).take 3
private def nonzeroMove := Stm.unless (eq (at_ cAmount) 0) moves
private def identify := identifyTokenProgram 443 (at_ cTokProg)

private theorem spl_text : spl = Stm.all (start ++ identify :: (guards ++ [nonzeroMove])) :=
  by decide +kernel

private theorem eight (T : Calls S) (B : Began g₀ g c A L D l)
    (v : IsVault g (D+l) (A 0)) (hc : c ∈ [4,5,8])
    (pre : Eval S n front g u) (pay : Eval S n spl u m) : c = 8 := by
  have h0 := (by decide : ∀ i ∈ [4,5,8], 0 < i) c hc
  have cert : [4,5,8].all (fun i =>
      ends (Watch.vault i (some 0) [] (.ix cxAmount) [] [] false) statements front
      (fun s => decide (cellAt s.cells .b8 countAt = some (.lit (.ofNat i))))) = true := by
    decide +kernel
  obtain ⟨s,h,I⟩ := Watch.ran T B h0 v pre (List.all_eq_true.mp cert c hc)
    (fun _ h => by cases h; exact ⟨h0,rfl⟩) (by simp) (by simp) Watch.ix_amt
  have text : spl = Stm.all (must 440 (eq (at_ countAt) 8) :: spl.list.drop 1) := by decide +kernel
  rw [text] at pay
  obtain ⟨_,test,_⟩ := all_cut (a := must 440 (eq (at_ countAt) 8))
    (l := spl.list.drop 1) (by decide +kernel) pay
  obtain ⟨x,hx,hy⟩ := eq_held (must_ok test).1
  cases hy
  rw [at_val] at hx
  have e : (8 : UInt64) = .ofNat c := I.core.cell (of_decide_eq_true h) hx
  exact (by decide : ∀ i ∈ [4,5,8], (8 : UInt64) = .ofNat i → i = 8) c hc e

private def different (key : List UInt64) : Test :=
  let d (i : Nat) := E.bin .xor (w8 (at_ cTokProg) (aKey + 8*i)) (.lit (key.getD i 0))
  ne (.bin .or (.bin .or (.bin .or (d 0) (d 1)) (d 2)) (d 3)) 0

private def matchKey (key : List UInt64) (j : Nat) :=
  Stm.unless (different key) (put cWhich (lit j))

private theorem id_text : identify =
    .seq (.seq (put cWhich 0) (.seq (matchKey Life.tokenKey 1) (matchKey token22Key 2)))
      (must 443 (ne (at_ cWhich) 0)) := by decide +kernel

private def initPart := Stm.seq (.seq front (.all start)) (put cWhich 0)
private def selected := Stm.seq initPart (put cWhich 1)

/-- On the selected key the final comparison cannot overwrite cWhich.
Only the first eight bytes are needed to distinguish these two constants. -/
private theorem not_second {b : GuestMem} (T : Calls S) (B : Began g₀ g 8 A L D l)
    (v : IsVault g (D+l) (A 0)) (classic : Classic g A)
    (run : Eval S n (.seq initPart (matchKey Life.tokenKey 1)) g b)
    (test : (different token22Key).val b = some false) : False := by
  have cert : ends (Watch.vault 8 (some 0) [] (.ix cxAmount) [] [(6,aKey)] false)
      statements (.seq initPart (matchKey Life.tokenKey 1))
      (fun s => decide (cellAt s.cells .b8 cTokProg = some (.ptr 6 0)) &&
        s.fresh.contains (6,aKey)) = true := by decide +kernel
  obtain ⟨s,h,I⟩ := Watch.ran T B (by decide : 0 < 8) v run cert
    (fun _ h => by cases h; exact ⟨by decide,rfl⟩) (by simp) (by simp) Watch.ix_amt
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨p,hp⟩ := I.core.cell_there h.1
  have ptr : (at_ cTokProg).val b = some (.ofNat (A 6)) :=
    (at_val ..).trans (hp.trans (congrArg some (I.core.cell h.1 hp).2.2))
  obtain ⟨x,hx,hz⟩ := ne_false test
  cases hz
  obtain ⟨w,z,hw,_,e⟩ := E.bin_some hx
  obtain ⟨q,y,hq,_,rfl⟩ := E.bin_some hw
  obtain ⟨a,b,ha,_,rfl⟩ := E.bin_some hq
  have zero := (xors e.symm).1
  obtain ⟨a',b',hr,hb,rfl⟩ := E.bin_some ha
  cases hb
  have eq : a' = token22Key.getD 0 0 := UInt64.xor_eq_zero_iff.mp zero
  have old : wd g (A 6 + aKey) = some a' :=
    (I.core.fresh _ _ h.2).2.2.symm.trans (ptr_ld (by decide) ptr hr)
  have first := congrArg Dg.a classic
  change (wAt g (.ofNat (A 6 + aKey) + .ofNat 0)).toBitVec = _ at first
  rw [ofNat_add, Nat.add_zero, wAt_load B.flat old, eq] at first
  exact absurd first (by decide +kernel)

private theorem select_classic {a b : GuestMem} (T : Calls S) (B : Began g₀ g 8 A L D l)
    (v : IsVault g (D+l) (A 0)) (classic : Classic g A)
    (pre : Eval S n front g u) (p : Eval S n (.all start) u a) (id : Eval S n identify a b) :
    Eval S n selected g b := by
  rw [id_text] at id
  obtain ⟨w,choose,last⟩ := Res.bind_ok id
  obtain ⟨j,zero,both⟩ := Res.bind_ok choose
  obtain ⟨k,one,two⟩ := Res.bind_ok both
  have beginning : Eval S n initPart g j := seq (seq pre p) zero
  obtain ⟨test,rfl⟩ := must_ok last
  rcases unless_ok two with ⟨_,rfl⟩ | ⟨ht,_⟩
  · rcases unless_ok one with ⟨_,rfl⟩ | ⟨_,yes⟩
    · have cert : ends (Watch.vault 8 (some 0) [] (.ix cxAmount) [] [] false)
          statements initPart (fun s => decide (cellAt s.cells .b8 cWhich = some (.lit 0))) =
          true := by decide +kernel
      obtain ⟨s,h,I⟩ := Watch.ran T B (by decide) v beginning cert
        (fun _ h => by cases h; exact ⟨by decide,rfl⟩) (by simp) (by simp) Watch.ix_amt
      obtain ⟨x,y,hx,hy,ne⟩ := ne_held test
      cases hy
      rw [at_val] at hx
      exact (ne (I.core.cell (of_decide_eq_true h) hx)).elim
    · exact seq beginning yes
  · exact (not_second T B v classic (seq beginning one) ht).elim

private def validated := Stm.seq selected (.all guards)
private def funding := moves.list.take 2
private def funded := Stm.seq validated (.all funding)
private def post := moves.list.drop 3

private def callBody (key : List UInt64) := Stm.all [
  tokenId key,
  ixAccount 0 (at_ cReserve) true false,
  ixAccount 1 (at_ cMintAcct) false false,
  ixAccount 2 (at_ cDest) true false,
  ixAccount 3 (at_ cVault) false true,
  .st .b1 (lit ixData) 0 (lit tTransferChecked),
  .st .b8 (lit ixData) 1 (at_ cAmount),
  .st .b1 (lit ixData) 9 (at_ cDecimals),
  cleanVaultSeeds (at_ cVault),
  invoke (lit tokenAt) 4 10 (some 4)]

private def sendOne := Stm.unless (ne (at_ cWhich) 1) (callBody Life.tokenKey)
private def sendTwo := Stm.unless (ne (at_ cWhich) 2) (callBody token22Key)

private theorem move_text : moves =
    Stm.all (funding ++ Stm.seq sendOne sendTwo :: post) := by decide +kernel

private theorem which (T : Calls S) (B : Began g₀ g 8 A L D l) (v : IsVault g (D+l) (A 0))
    {p : Stm} (run : Eval S n p g m)
    (cert : ends (Watch.vault 8 (some 0) [] (.ix cxAmount) [] [] false) statements p
      (fun s => decide (cellAt s.cells .b8 cWhich = some (.lit 1))) = true) :
    (at_ cWhich).val m = some 1 ∧ Flat m := by
  obtain ⟨s,h,I⟩ := Watch.ran T B (by decide) v run cert
    (fun _ h => by cases h; exact ⟨by decide,rfl⟩) (by simp) (by simp) Watch.ix_amt
  have cell := of_decide_eq_true h
  obtain ⟨x,hx⟩ := I.core.cell_there cell
  exact ⟨(at_val ..).trans (hx.trans (congrArg some (I.core.cell cell hx))),I.core.flat⟩

private theorem one_call (T : Calls S) (B : Began g₀ g 8 A L D l)
    (v : IsVault g (D+l) (A 0)) (classic : Classic g A) (nz : (shown g D).amount.toNat ≠ 0)
    (pre : Eval S n front g u) (pay : Eval S n spl u m) :
    ∃ a b, Eval S n funded g a ∧ Eval S n (callBody Life.tokenKey) a b ∧
      Flat b ∧ Eval S n (.all post) b m := by
  rw [spl_text] at pay
  obtain ⟨a,stage,r⟩ := Tail.cut start (identify :: (guards ++ [nonzeroMove])) pay
  obtain ⟨b,id,r⟩ := all_cut (a := identify) (l := guards ++ [nonzeroMove]) (by simp) r
  obtain ⟨j,checks,r⟩ := Tail.cut guards [nonzeroMove] r
  have valid : Eval S n validated g j := seq (select_classic T B v classic pre stage id) checks
  rcases unless_ok r with ⟨e,_⟩ | ⟨_,move⟩
  · have cert : ends (Watch.vault 8 (some 0) [] (.ix cxAmount) [] [] false)
        statements validated (fun s => decide (cellAt s.cells .b8 cAmount = some (.ix cxAmount))) =
        true := by decide +kernel
    obtain ⟨s,h,I⟩ := Watch.ran T B (by decide) v valid cert
      (fun _ h => by cases h; exact ⟨by decide,rfl⟩) (by simp) (by simp) Watch.ix_amt
    obtain ⟨x,hx,hy⟩ := eq_held e
    cases hy
    rw [at_val] at hx
    have zero : wd g (D + cxAmount) = some 0 := I.core.cell (of_decide_eq_true h) hx
    exact (nz (by unfold shown; rw [wAt_load B.flat zero]; rfl)).elim
  rw [move_text] at move
  obtain ⟨k,first,r⟩ := Tail.cut funding (Stm.seq sendOne sendTwo :: post) move
  obtain ⟨y,calls,rest⟩ := all_cut (a := Stm.seq sendOne sendTwo) (l := post) (by decide +kernel) r
  obtain ⟨w,firstCall,secondCall⟩ := Res.bind_ok calls
  have before : Eval S n funded g k := seq valid first
  have h1 := (which T B v before (by decide +kernel)).1
  rcases unless_ok firstCall with ⟨e,_⟩ | ⟨_,send⟩
  · obtain ⟨x,y,hx,hy,ne⟩ := ne_held e
    cases hy; cases h1.symm.trans hx; exact (ne rfl).elim
  obtain ⟨h2,fw⟩ := which T B v (seq before send) (by decide +kernel)
  rcases unless_ok secondCall with ⟨_,rfl⟩ | ⟨e,_⟩
  · exact ⟨k,_,before,send,fw,rest⟩
  · obtain ⟨x,hx,hy⟩ := ne_false e
    cases hy; cases h2.symm.trans hx

private def beforeByte := (callBody Life.tokenKey).list.take 7
private def putByte := Stm.st .b1 (lit ixData) 9 (at_ cDecimals)
private def afterByte := (callBody Life.tokenKey).list.drop 8 |>.dropLast
private def invokeNow := Stm.sys sysInvoke [lit ixAt, lit infosAt, 4, lit signersAt, 1]

private theorem body_text : callBody Life.tokenKey =
    Stm.all (beforeByte ++ putByte :: (afterByte ++ [invokeNow])) := by decide +kernel

private def toByte := Stm.seq funded (.all beforeByte)
private def prepared := Stm.seq (.seq toByte putByte) (.all afterByte)

private def bound (s : AccountScan.St) : Bool :=
  decide (cellAt s.cells .b8 cDecimals = some (.ix cxDecimals)) &&
    s.facts.any fun f => decide ((JmpCond.le, HV.ix cxDecimals, HV.lit 255) = f)

/-- The one-byte store preserves all the decimals committed as a word. -/
private theorem decimals_byte {a b : GuestMem} (T : Calls S) (B : Began g₀ g 8 A L D l)
    (v : IsVault g (D+l) (A 0)) (pre : Eval S n toByte g a)
    (byte : Eval S n putByte a b) (rest : Eval S n (.all afterByte) b m) :
    (shown g D).decimals.toNat ≤ 255 ∧
    m.load .b1 (.ofNat (ixData + 9)) = some ⟨(shown g D).decimals⟩ := by
  have cert : ends (Watch.vault 8 (some 0) [] (.ix cxAmount) [] [] false)
      statements toByte bound = true := by decide +kernel
  obtain ⟨s,h,I⟩ := Watch.ran T B (by decide) v pre cert
    (fun _ h => by cases h; exact ⟨by decide,rfl⟩) (by simp) (by simp) Watch.ix_amt
  simp only [bound, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_,hf,e⟩ := List.any_eq_true.mp h.2
  rw [← of_decide_eq_true e] at hf
  obtain ⟨x,y,hx,hy,le⟩ := (I.core.facts _ _ _ hf).2.2
  change wd g (D + cxDecimals) = some x at hx
  change y = 255 at hy
  subst y
  have small : x.toNat ≤ 255 := by simpa [evalJcc64, UInt64.le_iff_toNat_le] using le
  have fit : lowOf .b1 x = x := by
    rw [Life.low_one]
    apply UInt64.toNat_inj.mp
    simp; omega
  have wr := Res.of_ok byte
  change ((at_ cDecimals).val a).bind (fun y => a.store .b1 (.ofNat (ixData+9)) y) = some b at wr
  obtain ⟨z,hz,store⟩ := Option.bind_eq_some_iff.mp wr
  rw [at_val] at hz
  have xz : wd g (D+cxDecimals) = some z := I.core.cell h.1 hz
  cases hx.symm.trans xz
  have written := store_load_low I.core.flat store
  have keep := foot_keeps T.tidy.tidy _ _ _ _ (show (Stm.all afterByte).foot = some _ from rfl)
    _ _ (store_keeps I.core.flat store).flat rest
  unfold shown
  rw [wAt_load B.flat hx, keep.load (store_keeps I.core.flat store).flat (by decide +kernel), written, fit]
  exact ⟨small,rfl⟩

private def trackWords := keys 5 aKey ++ fields.map fun o => (2,o)

private def placed (s : AccountScan.St) : Bool :=
  let atWord p h := decide (cellAt s.cells .b8 p = some h)
  atWord ixAt (.lit (.ofNat tokenAt)) &&
  atWord (ixAt+8) (.lit (.ofNat metasAt)) && atWord (ixAt+16) (.lit 4) &&
  atWord (ixAt+24) (.lit (.ofNat ixData)) && atWord (ixAt+32) (.lit 10) &&
  AccountScan.flag s ixData 12 && atWord (ixData+1) (.ix cxAmount) &&
  matchedKey s 5 aKey cxMint && matchedKey s 2 (aData + tkMint) cxMint &&
  matchedKey s 2 (aData + tkOwner) cxRecipient &&
  fields.all (fun o => s.fresh.contains (2,o)) &&
  (List.range 4).all fun i =>
    atWord (tokenAt + 8*i) (.lit (Life.tokenKey.getD i 0)) &&
    decide (AccountScan.named s i = some (position i)) &&
    AccountScan.flag s (metasAt + 16*i + 8) (if writable i then 1 else 0)

private theorem layout : ends (Watch.vault 8 (some 0) [] (.ix cxAmount) [] trackWords false)
    statements prepared placed = true := by decide +kernel

def mintOf (g : GuestMem) (a : Nat) := dgOf g (.ofNat (a + (aData + tkMint)))
def authorityOf (g : GuestMem) (a : Nat) := dgOf g (.ofNat (a + (aData + tkOwner)))
def tokensOf (g : GuestMem) (a : Nat) := num g (a + (aData + tkAmount))

/-- The recipient committed by the leaf is the token authority, not the
address of the account containing the tokens. -/
structure Destination (g : GuestMem) (A : Nat → Nat) (x : ExitV3) : Prop where
  mintKey : dgOf g (.ofNat (A 5 + aKey)) = x.mint
  mint : mintOf g (A 2) = x.mint
  recipient : authorityOf g (A 2) = x.recipient
  decimals : x.decimals.toNat ≤ 255

/-- A successful invocation and the exact words preserved on each side
of it. These are equalities between the *caller* memories. -/
structure Charge (S : Runtime) (g z : GuestMem) (A : Nat → Nat) (x : ExitV3)
    (a b : GuestMem) : Prop where
  destination : Destination g A x
  site : Site S a b A x
  flat : Flat z
  before : ∀ o ∈ fields, wd a (A 2 + o) = wd g (A 2 + o)
  after : ∀ o ∈ fields, wd z (A 2 + o) = wd b (A 2 + o)

private theorem emit {a b : GuestMem} (T : Calls S) (B : Began g₀ g 8 A L D l)
    (v : IsVault g (D+l) (A 0)) (first : Eval S n funded g a)
    (run : Eval S n (callBody Life.tokenKey) a b) :
    ∃ p, Destination g A (shown g D) ∧ Site S p b A (shown g D) ∧
      ∀ o ∈ fields, wd p (A 2 + o) = wd g (A 2 + o) := by
  rw [body_text] at run
  obtain ⟨j,front',rest⟩ := Tail.cut beforeByte (putByte :: (afterByte ++ [invokeNow])) run
  obtain ⟨k,store,rest⟩ := all_cut (a := putByte) (l := afterByte ++ [invokeNow]) (by simp) rest
  obtain ⟨p,rest,call⟩ := Tail.cut afterByte [invokeNow] rest
  obtain ⟨ls,hl,ran⟩ := sys_ran call
  cases hl
  have start' : Eval S n toByte g j := seq first front'
  obtain ⟨small,byte⟩ := decimals_byte T B v start' store rest
  have done : Eval S n prepared g p := seq (seq start' store) rest
  obtain ⟨s,h,I⟩ := Watch.ran T B (by decide) v done layout
    (fun _ h => by cases h; exact ⟨by decide,rfl⟩) (by simp) (by simp) Watch.ix_amt
  simp only [placed,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨prog,metas⟩,count⟩,data⟩,len⟩,tag⟩,amt⟩,mintKey⟩,mint⟩,dest⟩,fresh⟩,all⟩ := h
  have each := fun i (hi : i < 4) => List.all_eq_true.mp all i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at each
  have name := fun i (hi : i < 4) => AccountScan.named_ok I.core (each i hi).1.2
  refine ⟨p,⟨matched_key B.flat I.core mintKey, matched_key B.flat I.core mint,
    matched_key B.flat I.core dest,small⟩,?_,fun o ho =>
    (I.core.fresh _ _ (List.contains_iff_mem.mp (List.all_eq_true.mp fresh o ho))).2.2⟩
  refine ⟨⟨fun _ r => I.core.cell metas r, fun _ r => I.core.cell count r, by decide,
    ?_,fun i hi => (name i hi).key,?_,fun i hi => (name i hi).info.1⟩,
    fun _ r => I.core.cell prog r, fun i hi _ r => I.core.cell (each i hi).1.1 r,
    fun _ r => I.core.cell data r, fun _ r => I.core.cell len r, ?_, ?_,
    fun _ r => Option.some.inj (r.symm.trans byte), ran⟩
  · intro i hi
    have top := B.walked.walk.top (position i) (name i hi).lt
    have := B.walked.high
    omega
  · intro i hi
    have h := flag_says I.core (each i hi).2
    cases e : writable i <;> simp only [e,Bool.false_eq_true,ite_false,ite_true,low_byte0,low_byte1] at h ⊢ <;> exact h
  · have h := flag_says I.core tag
    rw [low_tags (by decide)] at h
    exact h
  · intro x hx
    have hr : wd g (D + cxAmount) = some x := I.core.cell amt hx
    unfold shown
    rw [wAt_load B.flat hr]

/-- Successful dispatch alone determines the CPI request and returned
words to watch. No hypothesis about the callee's arithmetic is needed. -/
theorem claim_site (T : Calls S) (B : Began g₀ g c A L D l) (v : IsVault g (D+l) (A 0))
    (r : Dispatched S g z opClaimExit) (classic : Classic g A)
    (direct : (shown g D).recipient ≠ settlerSentinel)
    (value : (shown g D).callHash = Dg.zero) (token : (shown g D).mint ≠ Dg.zero)
    (nz : (shown g D).amount.toNat ≠ 0) :
    c = 8 ∧ ∃ a b, Charge S g z A (shown g D) a b := by
  have hc := r.counts B
  cases r with
  | claimExit run =>
    obtain ⟨u,m,pre,last,h⟩ := value_path T B v run direct value
    obtain ⟨_,pay⟩ := h.resolve_left fun h => token h.1
    have count := eight T B v hc pre pay
    subst c
    obtain ⟨a,b,fund,call,fb,tail⟩ := one_call T B v classic nz pre pay
    obtain ⟨p,dest,site,before⟩ := emit T B v fund call
    obtain ⟨fz,close⟩ := finish_token T B v pre pay last
    have keep := foot_keeps T.tidy.tidy _ _ _ _ (show (Stm.all post).foot = some _ from rfl)
      _ _ fb tail
    refine ⟨rfl,p,b,dest,site,fz,before,fun o ho => (close o ho).trans ?_⟩
    have small : o ≤ 152 := (by decide : ∀ j ∈ fields, j ≤ 152) o ho
    have lo := B.walked.walk.low 2 (by decide)
    have top := B.walked.walk.top 2 (by decide)
    have := B.walked.high
    apply keep.wd fb (by omega)
    intro w hw
    have lim := (by decide +kernel : ∀ y ∈ ((Stm.all post).foot.getD []), y.1 + y.2 ≤ input) w hw
    exact Or.inr (by omega)

#assert_std_axioms claim_site
end SolanaLift.Vault.Clean.Credit
