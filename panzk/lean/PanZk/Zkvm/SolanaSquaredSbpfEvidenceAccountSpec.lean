-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputKeys
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountHead

/-! A successful account walk. Each step reads both columns of a message key,
checks the program and any required wallet witness, and contributes both
ledger leaves. Only the payer's pre-execution leaf has the fee added back.
The lamport accumulator uses the post-fee balances throughout. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

structure Holding where
  token : Bool
  mint : Bool
  asset : Word
  amount : Word

def Holds.val (V : Nat → Word) (h : Holds) : Holding :=
  ⟨(V h.token.id).getLsbD 0, (V h.mint.id).getLsbD 0, V h.asset.id, V h.amount.id⟩

def Holds.Bound (h : Holds) (n : Nat) : Prop :=
  h.token.id < n ∧ h.mint.id < n ∧ h.asset.id < n ∧ h.amount.id < n

def accountLeaf (key digest : Dg) (h : Holding) (lamports : Word) : List Dg :=
  let tag := if h.mint then 3#64 else if h.token then 2#64 else 1#64
  [key, digest, ⟨tag,lamports,h.asset,h.amount⟩, Dg.zero,Dg.zero,Dg.zero]

def holdingMint (ours : Bool) (len : Word) := decide (len = 82#64) && ours
def holdingAccount (ours : Bool) (len : Word) := decide (len = 165#64) && ours

def holdingToken (ours : Bool) (len : Word) (d : Nat → Word) :=
  holdingAccount ours len && decide ((d 6 >>> 32 &&& 255#64) ≠ 0#64) &&
    decide ((d 6 >>> 40 ||| (d 7 &&& 255#64)) = 0#64)

def holdingKey (key : Dg) (mint : Bool) (d : Nat → Word) : Dg :=
  if mint then key else ⟨d 0,d 1,d 2,d 3⟩

def holdingAmount (mint token : Bool) (d : Nat → Word) : Word :=
  (if mint then ((d 4 >>> 32) ^^^ (d 5 <<< 32)) else d 8) &&& maskOf (token || mint)

structure HoldingOk (H : Comp) (Q : Asked) (key : Dg) (ours : Bool) (len : Word)
    (d : Nat → Word) (h : Holding) : Prop where
  layout : ours = true → (holdingMint ours len || holdingAccount ours len) = true
  mint : h.mint = holdingMint ours len
  token : h.token = holdingToken ours len d
  asked : ChainIn H Q Dg.zero (assetOfL (holdingKey key h.mint d))
  allowed :
    let entry := (mintOf H (holdingKey key h.mint d)).a
    ((h.token || h.mint) && (decide (entry = 0#64) || decide (entry >>> 48 = 0x351d#64))) = false
  asset : h.asset = (mintOf H (holdingKey key h.mint d)).a &&& maskOf (h.token || h.mint)
  amount : h.amount = holdingAmount h.mint h.token d
  bound : h.amount.toNat < 2^62

def accountHeader (mem : Heap) (c : Word) (after : Bool) : List Word :=
  (List.range 11).map fun i => if after then (mem (c + w64 i)).2 else (mem (c + w64 i)).1

def token2022Spec : Dg :=
  ⟨0xde8f75eee1f6dd06#64, 0xdacd6ce4bc5d4218#64, 0x270db9834dfc1ab6#64, 0xfc8ba1d828f9bdfe#64⟩

def belowSpec := headDgOf (literalWords "SolanaSquared account gone below").2

def programOwner : Dg :=
  let two := 0x0202020202020202#64
  ⟨two,two,two,two⟩

def rentWord (n : Word) := (((n <<< 4) - n) + (n <<< 9)) + (n <<< 11)

def flagBit (b : Bool) (s : Nat) := (maskOf b &&& 1#64) <<< s

def headerFlags (payer writable program : Bool) : Word :=
  (255#64 ^^^ flagBit payer 8) ^^^ (flagBit writable 16 ^^^ flagBit program 24)

def kindBits (after came : Bool) (h : Holding) (gone : Bool) : Word :=
  ((w64 after.toNat ^^^ flagBit came 1) ^^^ (flagBit h.token 2 ^^^ flagBit h.mint 3)) ^^^
    flagBit gone 4

def amountWords (mem : Heap) (c : Word) (ours : Bool) :=
  [0,1,2,3,4,5,13,14,8].map fun j => if ours then mem (c + w64 (11+j)) else (0#64,0#64)

structure AccountView where
  i : Word
  n : Word
  ro : Word
  key : Dg
  invoked : Dg
  cells : Word
  mark : Word
  came : Bool
  root : Word
  name : Word
  b : List Word
  a : List Word
  here : Bool

namespace AccountView

def payer (v : AccountView) := decide (v.i = 0#64)
def writable (v : AccountView) := v.payer || decide ((v.i + v.ro).toNat < v.n.toNat)
def program (v : AccountView) := decide (v.name ≠ 0#64) ||
  (decide (v.key = Dg.zero) || decide (v.key = bridgeIdSpec))
def owner (v : AccountView) := headDgOf (v.b.drop 5)
def owner' (v : AccountView) := headDgOf (v.a.drop 5)
def lam (v : AccountView) := v.b.getD 9 0#64
def lam' (v : AccountView) := v.a.getD 9 0#64
def len (v : AccountView) := v.b.getD 10 0#64
def len' (v : AccountView) := v.a.getD 10 0#64
def same (v : AccountView) := decide (v.owner = v.owner')
def own (v : AccountView) := decide (v.owner = v.invoked) && v.writable
def empty (v : AccountView) := decide (v.owner = Dg.zero) && decide (v.len = 0#64)
def empty' (v : AccountView) := decide (v.owner' = Dg.zero) && decide (v.len' = 0#64)
def isToken (v : AccountView) := decide (v.owner = tokenIdSpec)
def is2022 (v : AccountView) := decide (v.owner = token2022Spec)
def stays (v : AccountView) := ((v.isToken || v.is2022) && v.same) ||
  (decide (v.owner' = bridgeIdSpec) || decide (v.owner' = belowSpec))
def gone (v : AccountView) := (decide (v.lam' = 0#64) && !v.stays) && !v.program
def ours (v : AccountView) := (v.isToken && !v.came) && !v.program
def ours' (v : AccountView) := (v.ours && v.same) && !v.gone
def before (v : AccountView) := v.lam + if v.payer then feeW else 0#64
def span (v : AccountView) := 11 + (max v.len.toNat v.len'.toNat + 7) / 8
def changed (v : AccountView) (count : Word) :=
  !((decide (v.len = v.len') && v.same) && decide (count = 0#64)) || v.gone

end AccountView

structure AccountRead (mem : Heap) (Program : RegionPost) (i p : Word) (cs : List Word)
    (v : AccountView) : Prop where
  index : v.i = i
  n : v.n = ((mem (mem (p + 2#64)).1).2 >>> 24 &&& 255#64)
  ro : v.ro = ((mem (mem (p + 2#64)).1).2 >>> 16 &&& 255#64)
  key : v.key = keyAtSpec mem (mem (p + 2#64)).1 i
  invoked : v.invoked = recAt mem (cs.getD 10 0#64)
  record :
    let ptr := (mem (p + 3#64)).1 + (i <<< 2)
    v.cells = (mem ptr).1 ∧ v.mark = (mem (ptr + 1#64)).1 ∧
      v.came = (mem (ptr + 1#64)).2.getLsbD 0 ∧ v.root = (mem (ptr + 2#64)).2 ∧
      Program (mem (ptr + 2#64)).1 (mem (ptr + 3#64)).1 v.key.words v.name
  b : v.b = accountHeader mem v.cells false
  a : v.a = accountHeader mem v.cells true
  address : headDgOf (v.b.drop 1) = v.key
  flags : v.b.getD 0 0#64 = headerFlags v.payer v.writable v.program
  here : v.here = decide (cs.getD 11 0#64 ≠ 0#64)

structure AccountAccess (Curve : RegionPost) (v : AccountView) : Prop where
  balance : v.lam.toNat < 2^57
  balance' : v.lam'.toNat < 2^57
  length : v.len.toNat < 2^23
  growth : v.len'.toNat ≤ v.len.toNat + 10240
  signer : v.payer = true → v.program = false
  loader : v.program = true → v.owner = programOwner ∧ v.lam = 1#64 ∧ v.len = 0#64
  executable : v.program = true → v.same = true ∧ v.lam = v.lam'
  walletPayer : v.payer = true → v.empty = true
  wallet : (((!v.program && v.empty) && !v.came) && !v.here) = true →
    ∃ ret, Curve v.root 0#64 v.key.words ret
  readOnly : v.writable = false → v.lam = v.lam'
  nonOwner : v.own = false → v.same = true ∧ v.lam.toNat ≤ v.lam'.toNat
  owner : (v.same || v.empty') = true
  keepsToken : ((v.came && (v.isToken || v.is2022)) && !v.same) = false
  closing : v.gone = true → v.len'.toNat ≤ v.len.toNat
  rentFor : (v.came || (v.own && v.here)) = true → (v.empty' || v.gone) = true ∨
    (rentWord (v.len' + 128#64)).toNat ≤ v.lam'.toNat ∨ (v.len = v.len' ∧ v.lam.toNat ≤ v.lam'.toNat)
  token2022 : (v.is2022 && !v.came) = false

/-- In particular, every marked account is subject to the rent check. -/
theorem AccountAccess.rent {Curve : RegionPost} {v : AccountView} (a : AccountAccess Curve v)
    (hc : v.came = true) : (v.empty' || v.gone) = true ∨
    (rentWord (v.len' + 128#64)).toNat ≤ v.lam'.toNat ∨ (v.len = v.len' ∧ v.lam.toNat ≤ v.lam'.toNat) :=
  a.rentFor (by simp [hc])

structure AccountImages where
  h : Holding
  h' : Holding
  digest : Dg
  digest' : Dg

def AccountImages.left (x : AccountImages) (v : AccountView) := accountLeaf v.key x.digest x.h v.before
def AccountImages.right (x : AccountImages) (v : AccountView) := accountLeaf v.key x.digest' x.h' v.lam'
def AccountImages.pair (x : AccountImages) (H : Comp) (v : AccountView) :=
  [chain H (x.left v), chain H (x.right v)]

structure AccountDataOk (H : Comp) (Q : Asked) (mem : Heap) (v : AccountView)
    (x : AccountImages) : Prop where
  amounts : HoldingOk H Q v.key v.ours v.len
    (fun j => ((amountWords mem v.cells v.ours).getD j (0#64,0#64)).1) x.h
  amounts' : HoldingOk H Q v.key v.ours' v.len'
    (fun j => ((amountWords mem v.cells v.ours).getD j (0#64,0#64)).2) x.h'
  digests : ∃ r, DataHeadOk mem v.cells (kindBits false v.came x.h false) [v.mark] r ∧
    x.digest = recAt mem (mem r).1 ∧
    (v.changed (mem r).2 = true → ∃ r', DataHeadOk mem v.cells (kindBits true v.came x.h' v.gone)
      [v.mark] r' ∧ x.digest' = recAt mem (mem r').1) ∧
    (v.changed (mem r).2 = false → x.digest' = x.digest)
  unchanged : v.own = false → (v.len = v.len' ∧ v.same = true) ∧ x.digest = x.digest'
  sameAmount : v.own = false → x.h.amount = x.h'.amount

structure AccountAccum where
  tx : Dg
  claim : Dg
  lost : Word
  counted : Word

def AccountAccum.carry (r : AccountAccum) (cs : List Word) :=
  r.tx.words ++ r.claim.words ++ [r.lost,r.counted,cs.getD 10 0#64,cs.getD 11 0#64]

def AccountAccum.output (r : AccountAccum) (mem : Heap) (ret : Word) :=
  let did := mem (mem ret).1
  recAt mem did.1 = r.tx ∧ recAt mem did.2 = r.claim ∧ (mem (mem ret).2) = (r.lost,r.counted)

def pairClaim (H : Comp) (v : AccountView) (x : AccountImages) :=
  [⟨6#64,0#64,0#64,0#64⟩, chain H (x.pair H v)]

structure AccountHashes (H : Comp) (Q : Asked) (mem : Heap) (cs : List Word)
    (v : AccountView) (x : AccountImages) (r : AccountAccum) : Prop where
  before : ChainIn H Q Dg.zero (x.left v)
  after : ChainIn H Q Dg.zero (x.right v)
  pair : ChainIn H Q Dg.zero (x.pair H v)
  txAsked : Q (dgAt cs 0) v.key
  claimAsked : ChainIn H Q (dgAt cs 4) (pairClaim H v x)
  tx : r.tx = if v.program then dgAt cs 0 else H (dgAt cs 0) v.key
  claim : r.claim = if v.program then dgAt cs 4 else chainFrom H (dgAt cs 4) (pairClaim H v x)
  lost : r.lost = cs.getD 8 0#64 + v.lam - v.lam'
  counted : r.counted = cs.getD 9 0#64 + w64 (differentCells mem v.cells v.span)

inductive AccountOk (H : Comp) (Q : Asked) (mem : Heap) (Program Curve : RegionPost) : RegionPost where
  | finish {i p cs v x r ret} (rd : AccountRead mem Program i p cs v)
      (access : AccountAccess Curve v) (data : AccountDataOk H Q mem v x)
      (hashes : AccountHashes H Q mem cs v x r) (stop : v.n.toNat ≤ (i + 1#64).toNat)
      (output : r.output mem ret) : AccountOk H Q mem Program Curve i p cs ret
  | more {i p cs v x r ret} (rd : AccountRead mem Program i p cs v)
      (access : AccountAccess Curve v) (data : AccountDataOk H Q mem v x)
      (hashes : AccountHashes H Q mem cs v x r) (next : (i + 1#64).toNat < v.n.toNat)
      (rest : AccountOk H Q mem Program Curve (i + 1#64) p (r.carry cs) ret) :
      AccountOk H Q mem Program Curve i p cs ret

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
