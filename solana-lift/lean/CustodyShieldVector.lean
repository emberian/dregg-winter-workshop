-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CustodyJointShield
import PanZk.Zkvm.SolanaSquaredPool5ShieldFunding
import Lean.Data.Json

namespace SolanaLift.Vault.Settle.CustodyHeader.Inner.Claimed.Vector

open PanZk.Zkvm PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book hiding Row
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint
open SolanaLift.Ran (keccak)
set_option autoImplicit false

/-! Compare the statement spines in the production reader's geometry.
Only public words are exported. These small heaps are not executions.
Proof verification and the private account writes are checked separately. -/

def outHeap (post : Dg) (words : List Word) : Heap := fun p =>
  if p = 60 then (62,64)
  else if p = 62 then (post.a, post.b)
  else if p = 63 then (post.c, post.d)
  else (words.getD (p.toNat - 64) 0, p+1)

def pack (words : List Word) (p : Word) : Word × Word :=
  let i := (p.toNat - 200) * 2
  (words.getD i 0, words.getD (i+1) 0)

def leaf (pre inst post : Dg) (outs : List Word) : Entry :=
  ⟨outHeap post outs, ⟨0,0,0,0x100000000,60,0,0,pre.words ++ inst.words⟩⟩

def closing (pre inst post fixed : Dg) (slot : Word) (step closed : List Word) : Entry :=
  let stated := List.replicate 4 0 ++ [0,0,0,0x100000000] ++ pre.words ++
    [60,0,0] ++ post.words ++ inst.words ++ step
  let m : Heap := fun p =>
    if p = 0 then (100,slot) else if p = 104 then (0,100)
    else if p.toNat ≥ 200 then pack stated p else outHeap post closed p
  ⟨m, ⟨9,0,0,0x100000000,60,0,0,pre.words ++ inst.words ++ fixed.words⟩⟩

def joint (pre inst post fixed : Dg) (slot : Word) (closed : List Word) : Heap :=
  let stated := List.replicate 4 0 ++ [9,0,0,0x100000000] ++ pre.words ++
    [60,0,0] ++ post.words ++ inst.words ++ fixed.words ++ closed
  fun p => if p = 9 then (0,20) else if p = 39 then (100,slot)
    else if p = 104 then (0,100) else pack stated p

def exercise (pre inst post fixed : Dg) (slot : Word) (cs : List Dg)
    (step closed : List Word) (ps : List Part) : Bool := Id.run do
  let m := joint pre inst post fixed 1 closed
  let l := leaf pre inst post step
  let c := closing pre inst post fixed slot step closed
  let good := check Pool5ShieldPayer.hashPair m fixed inst pre post ps l c cs
  let bad := closed.set 1 17
  return good && dgAt closed 1 == Dg.zero &&
    (Fold.kidAt c.mem 0).pre == pre &&
    (Fold.kidAt c.mem 0).post == post &&
    !(check Pool5ShieldPayer.hashPair m fixed inst pre post ps l c []) &&
    !(check Pool5ShieldPayer.hashPair m fixed inst pre post ps l c (cs ++ cs)) &&
    !(check Pool5ShieldPayer.hashPair m fixed inst pre post ps l (closing pre inst post fixed 1 step closed) cs) &&
    !(check Pool5ShieldPayer.hashPair (joint pre inst post fixed 5 closed) fixed inst pre post ps l c cs) &&
    !(check Pool5ShieldPayer.hashPair (joint pre inst post fixed 1 bad) fixed inst pre post ps l
      (closing pre inst post fixed slot step bad) cs) &&
    !(check Pool5ShieldPayer.hashPair m fixed inst pre post ps l (closing pre inst post fixed slot closed closed) cs) &&
    !(check Pool5ShieldPayer.hashPair m fixed inst pre post ps l (closing pre inst post fixed slot step step) cs)

def u (bs : List UInt8) (p : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (((bs.drop p).take 8).foldr (fun b n => b.toNat + 256*n) 0)

def dg (b : List UInt8) (p : Nat) : Dg :=
  ⟨u b p, u b (p+8), u b (p+16), u b (p+24)⟩

def readS (b : List UInt8) : Settled :=
  ⟨dg b 8, dg b 40, dg b 72, dg b 104, dg b 136, u b 168, u b 176, dg b 184, dg b 216, u b 248, u b 256⟩

def readX (b : List UInt8) : Opening :=
  ⟨u b 264, u b 272, u b 280, u b 288, dg b 296, dg b 328, dg b 360, dg b 392,
    dg b 424, u b 456, dg b 464, dg b 496, u b 528, u b 536, dg b 544, dg b 576⟩


open Lean (Json)

abbrev Read := Except String

private def expect (b : Bool) (msg : String) : Read Unit :=
  if b then pure () else throw msg

private def word (j : Json) : Read Word := do
  let n ← j.getNat?
  expect (n < 2^64) "word overflows u64"
  return BitVec.ofNat 64 n

private def words (j : Json) : Read (List Word) := do
  (← j.getArr?).toList.mapM word

private def root (j : Json) : Read Dg := do
  let [a,b,c,d] ← words j | throw "expected four digest lanes"
  return ⟨a,b,c,d⟩

private def field (j : Json) (name : String) : Read Dg := do
  root (← j.getObjVal? name)

private def digit (c : Char) : Read Nat :=
  if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
  else throw "expected lowercase hex"

private def unhex : List Char → Read (List UInt8)
  | [] => pure []
  | [_] => throw "odd hex length"
  | x :: y :: xs => do
    let a ← digit x
    let b ← digit y
    return UInt8.ofNat (16*a+b) :: (← unhex xs)

private def deposit (j : Json) : Read Crossing := do
  let [recipient, data, tag] ← (← j.getArr?).toList.mapM root
    | throw "expected three deposit blocks"
  let d : Crossing := ⟨recipient, tag.b, tag.c, data⟩
  expect (d.blocks 1 == [recipient, data, tag]) "deposit tag"
  return d

/-- Compare the two-note credit to the *registered* v5 wrapper. The
program's raw key and both amounts come from the exported public data. -/
private def readCredit (inst raw : Dg) (credit receiver : Json) : Read Dg := do
  let blocks ← (← (← credit.getObjVal? "blocks").getArr?).toList.mapM root
  let [tx,key,com,moves,prior,vk,ledger,place] := blocks | throw "expected eight claim blocks"
  let g : Credit := ⟨tx, key, com, moves.a, moves.b, moves.c, prior, vk, inst, place.b, place.c⟩
  expect (ledger == inst && g.blocks == blocks) "credit instance, tag or padding"
  let H := Pool5ShieldPayer.hashPair
  let terms := RvCfgWrap.wrapTerms H Pool5Shield.shapeName raw
  let direct := Closing.boundKey H (chain H [Pool5Shield.shapeName]) raw g.asset
  expect ((← field receiver "args") == terms) "wrapper terms"
  expect (vk == Pool5Shield.Wrapped.boundVk H raw g.asset && vk != raw && vk != direct &&
    vk != terms) "bound verification key"
  let outputs ← words (← receiver.getObjVal? "outs")
  expect (outputs == [3, g.cash, g.tokens] ++ tx.words ++ [g.nonce, g.slot] ++ key.words ++ inst.words)
    "Shield amounts or placement"
  let claim ← field credit "digest"
  expect (chain H blocks == claim && chain H {g with vk := raw}.blocks != claim &&
    chain H {g with vk := direct}.blocks != claim &&
    chain H {g with nonce := g.nonce + 1}.blocks != claim) "credit digest controls"
  return claim

private def readFrame (j : Json) (pre post inst : Dg) (ps : List Part) : Read Unit := do
  let encoded ← (← j.getObjVal? "joint608").getStr?
  expect (encoded.length == 1216) "joint input length"
  let msg ← unhex encoded.toList
  let ws ← words (← j.getObjVal? "public")
  let s := readS msg
  let x := readX msg
  expect (s.pre == pre && s.post == post && x.installed == inst && shape x &&
    x.first.toNat + ps.length == x.past.toNat &&
    x.consumed.toNat + (total ps).deposits.length == s.consumedTo.toNat &&
    s.count == 0 && s.total == 0) "joint range, roots or exits"
  expect (jointBytes s x == msg && ws.length == 36 && ws.take 32 == s.words &&
    Caller.checkFrame s x ws) "76 input words or joint return"
  let wrong := { x with trailOut := {x.trailOut with b := x.trailOut.b + 1} }
  expect (!Caller.checkFrame s wrong ws && !Caller.checkFrame s x (ws.take 32) &&
    !Caller.checkFrame s x (ws.drop 32 ++ ws.take 32)) "trail or placement control"

def checkVector (j : Json) : Read Unit := do
  let inst ← field j "inst"
  let fixed ← field j "fixed"
  let raw ← field j "raw"
  let part ← j.getObjVal? "part0"
  let credit ← j.getObjVal? "credit"
  let step ← j.getObjVal? "step"
  let closed ← j.getObjVal? "closed"
  let claim ← readCredit inst raw credit (← j.getObjVal? "receiver")
  let deposits ← (← (← j.getObjVal? "deposits").getArr?).toList.mapM deposit
  let pre ← field part "pre"
  let mid ← field part "post"
  let post ← field credit "post"
  expect ((← field credit "pre") == mid && (← field step "pre") == pre &&
    (← field step "post") == post && (← field closed "pre") == pre &&
    (← field closed "post") == post) "physical roots"
  let first := (← word (← part.getObjVal? "acts")).toNat
  let second := (← word (← credit.getObjVal? "acts")).toNat
  let ps : List Part := [⟨mid, {acts := first, deposits}⟩, ⟨post, {acts := second, claims := [claim]}⟩]
  let slot ← word (← step.getObjVal? "key")
  expect (slot == 5 && (← word (← closed.getObjVal? "key")) == 1 &&
    (← words (← step.getObjVal? "args")) == inst.words &&
    (← words (← closed.getObjVal? "args")) == inst.words ++ fixed.words) "child slots or arguments"
  let child ← words (← step.getObjVal? "outs")
  let final ← words (← closed.getObjVal? "outs")
  expect (deposits.length == 1 && first == 2 && second == 2 && child.length == 13 &&
    final.length == 13 && final == (child.take 1 ++ Dg.zero.words ++ child.drop 5) &&
    exercise pre inst post fixed slot [claim] child final ps) "Step, Closing or residual control"
  readFrame j pre post inst ps

end SolanaLift.Vault.Settle.CustodyHeader.Inner.Claimed.Vector

def main : IO Unit := do
  let j ← IO.ofExcept (Lean.Json.parse (← (← IO.getStdin).getLine))
  IO.ofExcept (SolanaLift.Vault.Settle.CustodyHeader.Inner.Claimed.Vector.checkVector j)
  IO.println "Shield joint vector passed (2 parts, 1 deposit, 4 actions, 1 bound credit, 0 residual, 36 public words)"
