-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Finality.EthStep
import Dreggference.Finality.EthereumCheck
import Dsig.Sidecar.Bls.CertWitness
import Dsig.Sidecar.Bls.PairingWitness

/-!
# The Ethereum update circuits and their witnesses for recorded updates

`eth-step-emit OUT FILE...` writes, for mainnet (`dom = EthereumCheck.mainnet.domainAt 411392`,
`e0 = 411392`, under which every signature slot of the recordings lies):

* `OUT/eth_step.slcl`: `SlabCall.encode (SlabCall.ofSlabArx (EthStep.stepCircuit dom e0))`;
* `OUT/eth_step.slbc`: the `SLBC` of the circuit `EthStep.stepBlocked dom e0` returns;
* for update `k` (from 1) of the recorded file `NAME.json`: `OUT/NAME.k.vec`, every word below
  `stepWords` of a witness of `stepCircuit` (one run from word 0, in the vector format of
  `SolanaLift.Consensus.Emit`), then the 92 public words as the trailer; and `OUT/NAME.k.blocked.vec`,
  every word of a witness of the blocked program (the same words at `place j = j`, and each
  compression's region at `slotBase + 1024 k`), with the same trailer;
* `OUT/NAME.boot.vec`, the bootstrap circuit's witness, and per update the aggregate's inputs
  `NAME.k.bls` and the sidecar BLS witnesses `NAME.k.keys.wit`, `.cert.wit`, `.pairing.wit`.

`eth-step-emit --fold OUT FILE...` writes only what the cycle fold reads: the circuits,
`NAME.boot.vec` and every `NAME.k.blocked.vec`, after the same Step checks. A recording of hundreds
of periods is emitted so: its BLS witnesses would be about 50 MB and 25 s an update.

The stores are the light client's own (`EthereumCheck.bootCheck`, `stepCheck`): store `k`'s output
words are store `k + 1`'s input words. Before writing, the emitter checks every row of `stepRows`,
every compression instance against `Sha256Arx.prog.eval`, the signing root against
`Update.signingRoot`, the output store against `stepCheck`, and every row of the blocked program on
its witness; it stops at the first failure and names it.
-/

namespace Dreggference.Finality.EthStepEmit

open Lean (Json)
open Dsig.Compiler.SlabCircuit
open Dreggference.Finality Ssz EthereumChain EthereumCheck LightJson EthSlab EthStep
open PanZk.Passkey.Sha256Slab (wd sIdx wIdx scIdx aIdx eIdx rtIdx oIdx ocIdx smallS0L smallS1L
  bigS0L bigS1L sched1 sched2 sched3 chL majL rx1 rx2 rx3 t1L t2L newAL newEL kL sumLin
  compressRows)

set_option autoImplicit false

/-- The mainnet sync-committee domain from the Fulu fork on. -/
def e0 : Nat := 411392
def dom : Word := mainnet.domainAt e0

abbrev Wit := Array UInt64

@[inline] def view (a : Wit) : Nat → BitVec 64 := fun i => (a.getD i 0).toBitVec

def rowOk (w : Nat → BitVec 64) (r : SlabAndRow) : Bool :=
  (r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w == 0#64

@[inline] def put (a : Wit) (i : Nat) (x : Nat) : Wit := a.set! i (UInt64.ofNat x)

def putGroup (a : Wit) (g : Grp) (v : Word) : Wit := Id.run do
  let mut a := a
  for i in [0:8] do a := put a (g i) (be32 v i)
  return a

/-- A store at `b` (`stateOf`): no next committee is the zero chunk and known `0`. -/
def putState (a : Wit) (b : Nat) (s : State) : Wit :=
  let a := putGroup a (finG b) s.finalized
  let a := put a (slotW b) s.slot
  let a := putGroup a (srootG b) s.stateRoot
  let a := putGroup a (curG b) s.current
  let a := putGroup a (nxtG b) (s.next.getD Ssz.zero)
  put a (knownW b) (if s.next.isSome then 1 else 0)

def putHeader (a : Wit) (hb : Nat) (h : Header) : Wit :=
  let a := put a hb h.slot.toNat
  let a := putGroup a (at_ (hb + 1)) (chunk h.slot)
  let a := put a (hb + 9) h.proposer.toNat
  let a := putGroup a (at_ (hb + 10)) (chunk h.proposer)
  let a := putGroup a (at_ (hb + 18)) h.parent
  let a := putGroup a (at_ (hb + 26)) h.state
  putGroup a (at_ (hb + 34)) h.body

def putPayload (a : Wit) (pb : Nat) (e : Payload) : Wit := Id.run do
  let mut a := a
  for k in [0:17] do a := putGroup a (at_ (pb + 8 * k)) (e.fields k)
  let ints := [e.blockNumber, e.gasLimit, e.gasUsed, e.timestamp, e.blobGasUsed, e.excessBlobGas]
  for (x, j) in ints.zipIdx do a := put a (pb + 136 + j) x.toNat
  return a

def putPath (a : Wit) (b n : Nat) (p : List Word) : Check Wit := do
  unless p.length = n do throw s!"a path of {p.length} siblings where the circuit has {n}"
  let mut a := a
  for (v, k) in p.zipIdx do a := putGroup a (at_ (b + 8 * k)) v
  return a

def maskOfB (t : Bool) : Nat := if t then 2 ^ 64 - 1 else 0

/-- Run the compression instances in order (each reads only words written before it). -/
def runInsts (a : Wit) (xs : List (List Nat × List Nat)) : Wit := Id.run do
  let mut a := a
  for x in xs do
    let H : Vector UInt32 8 := Vector.ofFn fun i => (a.getD (x.1.getD i.val 0) 0).toUInt32
    let M : Vector UInt32 16 := Vector.ofFn fun j => (a.getD (x.1.getD (8 + j.val) 0) 0).toUInt32
    let o := Dsig.Emit.RealCrypto.sha256Compress H M
    for i in [0:8] do a := a.set! (x.2.getD i 0) o[i]!.toUInt64
  return a

/-- The witness of `stepCircuit dom e0` for the update `u` from the store `s`, given the store
`t` the light client reaches and the root `r` of the committee that signs. -/
def witness (s t : State) (u : Update) (r : Word) : Check Wit := do
  let mut a : Wit := Array.replicate stepWords 0
  -- ports
  a := putState a sIn s
  a := putGroup a signerG r
  for j in [0:8] do
    let mut x : Nat := 0
    for k in [0:64] do
      if h : 64 * j + k < 512 then
        if u.bits ⟨64 * j + k, h⟩ then x := x + 2 ^ k
    a := put a (bitsW + j) x
  a := putState a sOut t
  -- constants
  for i in [0:8] do a := put a (ivW + i) (Dsig.Emit.RealCrypto.shaH0[i]!).toNat
  a := put a padW 0x80000000
  a := put a (padW + 15) 512
  a := putGroup a domG dom
  a := put a oneW 1
  a := put a forkW (32 * e0 + 1)
  a := put a q342W 342
  -- the update
  a := putHeader a attH u.attested.beacon
  a := putHeader a finH u.finalized.beacon
  a := putPayload a attP u.attested.execution
  a := putPayload a finP u.finalized.execution
  a ← putPath a attX 4 u.attested.path
  a ← putPath a finX 4 u.finalized.path
  a ← putPath a finalityB 7 u.finalityPath
  let has := u.next.isSome
  match u.next with
  | some (root, path) =>
    a := putGroup a nextRootG root
    a ← putPath a nextB 6 path
  | none => pure ()
  a := put a sigW u.sigSlot
  -- selectors
  let slot := s.slot
  let (att, fin, sig) := (u.attSlot, u.finSlot, u.sigSlot)
  let (ps, pa, pf, pg) := (slot / 8192, att / 8192, fin / 8192, sig / 8192)
  let known := s.next.isSome
  let same := pg == ps
  let attN := known && pa == ps + 1
  let rot := known && pf == ps + 1
  let adv := decide (slot < fin)
  let rel := decide (slot < att)
  for (b, m, t) in [(hasB, hasM, has), (sameB, sameM, same), (attNB, attNM, attN), (rotB, rotM, rot),
      (advB, advM, adv), (relB, relM, rel)] do
    a := put (put a b (if t then 1 else 0)) m (maskOfB t)
  a := put a knownM (maskOfB known)
  for (m, t) in [(mHK, has && known), (mHKnA, has && known && !attN), (mKA, known && attN),
      (mKnA, known && !attN), (mKR, known && rot), (mKnR, known && !rot)] do
    a := put a m (maskOfB t)
  -- arithmetic
  a := put (put (put (put a pS ps) pA pa) pF pf) pG pg
  a := put a pS1 (ps + 1)
  a := put a sS1 (slot + 1)
  a := put a d1 (att - fin)
  a := put a a1 (att + 1)
  a := put a d2 (sig - att - 1)
  a := put a d3 (sig - (32 * e0 + 1))
  let (dA, vA) := if rel then (att - (slot + 1), att) else (0, slot + 1)
  a := put (put a d4 dA) tA vA
  let (dF, vF) := if adv then (fin - (slot + 1), fin) else (0, slot + 1)
  a := put (put a d5 dF) tF vF
  let (dS, vS) := if adv then (0, fin) else (slot - fin, slot)
  a := put (put a d6 dS) tS vS
  a := putGroup a newNextG ((u.next.map Prod.fst).getD Ssz.zero)
  -- participation
  let mut acc := 0
  a := put a accW 0
  for i in [0:512] do
    let bit := if h : i < 512 then (if u.bits ⟨i, h⟩ then 1 else 0) else 0
    acc := acc + bit
    a := put (put a (bitW + i) bit) (accW + i + 1) acc
  unless 342 ≤ acc do throw s!"{acc} participants"
  a := put a slackW (acc - 342)
  -- the compressions, then the signing root they compute
  a := runInsts a stepInsts
  for i in [0:8] do
    a := a.set! (msgG i) (a.getD (obS + 8 + i) 0)
  return a

/-- The witness of `bootCircuit` for the bootstrap `b` opening the store `s0` from its header's
root. -/
def bootWitness (b : Bootstrap) (s0 : State) : Check Wit := do
  let mut a : Wit := Array.replicate stepWords 0
  a := putGroup a rootG (b.header.beacon.root sha)
  a := putGroup a (curG sIn) b.current
  a := putState a sOut s0
  for i in [0:8] do a := put a (ivW + i) (Dsig.Emit.RealCrypto.shaH0[i]!).toNat
  a := put a padW 0x80000000
  a := put a (padW + 15) 512
  a := putHeader a attH b.header.beacon
  a := putPayload a attP b.header.execution
  a ← putPath a attX 4 b.header.path
  a ← putPath a finalityB 6 b.currentPath
  return runInsts a bootInsts

/-! ## Checks -/

def firstBadRow (w : Nat → BitVec 64) (rows : List SlabAndRow) : Option (Nat × SlabAndRow) :=
  rows.zipIdx.findSome? fun (r, k) => if rowOk w r then none else some (k, r)

def stateEq (s t : State) : Bool :=
  decide (s.finalized = t.finalized) && s.slot == t.slot && decide (s.stateRoot = t.stateRoot) &&
    decide (s.current = t.current) && decide (s.next = t.next)

def shaOk (w : Nat → BitVec 64) (x : List Nat × List Nat) : Bool :=
  x.2.map (Dsig.Compiler.SlabArx.low 32 w) ==
    Dsig.Curves.Sha256Arx.prog.eval (x.1.map (Dsig.Compiler.SlabArx.low 32 w))

def describeRow (w : Nat → BitVec 64) (r : SlabAndRow) : String :=
  let words := (r.a.terms ++ r.b.terms ++ r.c.terms).map (·.1) |>.eraseDups
  s!"a {r.a.eval w}, b {r.b.eval w}, c {r.c.eval w}; words " ++
    ", ".intercalate (words.map fun i => s!"{i} = {(w i).toNat}")

/-- Every row and instance of `stepCircuit` holds; the published signing root and output store
are the light client's. -/
def checkStep (a : Wit) (u : Update) (t : State) : Except String Unit := do
  let w := view a
  if let some (k, r) := firstBadRow w (stepRows dom e0) then
    throw s!"row {k} of stepRows fails: {describeRow w r}"
  for (x, k) in stepInsts.zipIdx do
    unless shaOk w x do throw s!"compression {k} disagrees with Sha256Arx.prog.eval"
  unless wordOf w msgG = u.signingRoot mainnet do throw "the signing root is not Update.signingRoot"
  unless stateEq (stateOf w sOut) t do throw "the output store words are not stepCheck's store"

/-- Every row and instance of `bootCircuit` holds, and its public store is `bootCheck`'s. -/
def checkBoot (a : Wit) (root : Word) (s0 : State) : Except String Unit := do
  let w := view a
  if let some (k, r) := firstBadRow w bootRows then
    throw s!"row {k} of bootRows fails: {describeRow w r}"
  for (x, k) in bootInsts.zipIdx do
    unless shaOk w x do throw s!"bootstrap compression {k} disagrees with Sha256Arx.prog.eval"
  unless wordOf w rootG = root do throw "the public root is not the trusted root"
  unless stateEq (stateOf w sOut) s0 do throw "the opened store words are not bootCheck's store"

/-! ## The blocked program's witness -/

/-- The carries of `x + y` as `addRow` names them: the carry out of every bit. -/
def carry (x y : BitVec 64) : BitVec 64 :=
  let s := x + y
  ((s ^^^ x ^^^ y) >>> 1) ||| (if s < x then 1#64 <<< 63 else 0#64)

/-- One region of `compressRows 0` (936 words) from the instance's 24 input words, row by row. -/
def region (ins : List UInt64) : Wit := Id.run do
  let mut r : Wit := Array.replicate 936 0
  for i in [0:8] do r := r.set! (sIdx 0 0 i) (ins.getD i 0)
  for j in [0:16] do r := r.set! (wIdx 0 j) (ins.getD (8 + j) 0)
  let ev (r : Wit) (l : SlabLin) : UInt64 := UInt64.ofBitVec (l.eval (view r))
  let cy (r : Wit) (x y : SlabLin) : UInt64 := UInt64.ofBitVec (carry (x.eval (view r)) (y.eval (view r)))
  for n in [0:48] do
    let c := cy r (smallS1L (wIdx 0 (n + 14))) (wd (wIdx 0 (n + 9)))
    r := r.set! (scIdx 0 n 0) c
    let c := cy r (sched1 0 n) (smallS0L (wIdx 0 (n + 1)))
    r := r.set! (scIdx 0 n 1) c
    let c := cy r (sched2 0 n) (wd (wIdx 0 n))
    r := r.set! (scIdx 0 n 2) c
    let v := ev r (sched3 0 n)
    r := r.set! (wIdx 0 (n + 16)) v
  for t in [0:64] do
    let v := ev r ⟨0, [(eIdx 0 (t + 3), .id)]⟩ &&& ev r ((wd (eIdx 0 (t + 2))).xor (wd (eIdx 0 (t + 1))))
    r := r.set! (rtIdx 0 t 0) v
    let v := ev r ((wd (aIdx 0 (t + 3))).xor (wd (aIdx 0 (t + 2)))) &&&
      ev r ((wd (aIdx 0 (t + 2))).xor (wd (aIdx 0 (t + 1))))
    r := r.set! (rtIdx 0 t 1) v
    let c := cy r (wd (eIdx 0 t)) (bigS1L (eIdx 0 (t + 3)))
    r := r.set! (rtIdx 0 t 2) c
    let c := cy r (rx1 0 t) (chL 0 t)
    r := r.set! (rtIdx 0 t 3) c
    let c := cy r (rx2 0 t) (kL t)
    r := r.set! (rtIdx 0 t 4) c
    let c := cy r (rx3 0 t) (wd (wIdx 0 t))
    r := r.set! (rtIdx 0 t 5) c
    let c := cy r (bigS0L (aIdx 0 (t + 3))) (majL 0 t)
    r := r.set! (rtIdx 0 t 6) c
    let c := cy r (t1L 0 t) (t2L 0 t)
    r := r.set! (rtIdx 0 t 7) c
    let c := cy r (wd (aIdx 0 t)) (t1L 0 t)
    r := r.set! (rtIdx 0 t 8) c
    let v := ev r (newAL 0 t)
    r := r.set! (aIdx 0 (t + 4)) v
    let v := ev r (newEL 0 t)
    r := r.set! (eIdx 0 (t + 4)) v
  for i in [0:8] do
    let c := cy r (wd (sIdx 0 0 i)) (wd (sIdx 0 64 i))
    r := r.set! (ocIdx 0 i) c
    let v := ev r (sumLin (wd (sIdx 0 0 i)) (wd (sIdx 0 64 i)) (ocIdx 0 i))
    r := r.set! (oIdx 0 i) v
  return r

/-- The blocked program's witness: `a` at `place j = j` below `shaBase`, then the compressions in
order, each region at `slotBase + 1024 k` computed from the words it reads and its output words
set to the low 32 bits of the region's output words (`instRows` names them by an AND row with
`0xFFFFFFFF`, `Sha256ArxChain.instRows_out`), so they equal the add-rotate-xor witness's. -/
def blockedWitness (a : Wit) : Except String Wit := do
  let mut b : Wit := Array.replicate blockedWords 0
  for j in [0:shaBase] do b := b.set! j (a.getD j 0)
  for (x, k) in stepInsts.zipIdx do
    let r := region (x.1.map fun i => b.getD i 0)
    if let some (q, _) := firstBadRow (view r) (compressRows 0) then
      throw s!"compression region {k}: row {q} of compressRows fails"
    for j in [0:936] do b := b.set! (slotBase + 1024 * k + j) (r.getD j 0)
    for i in [0:8] do b := b.set! (x.2.getD i 0) ((r.getD (oIdx 0 i) 0) &&& 0xFFFFFFFF)
  return b

/-- Every AND row of the blocked program (its block's instances, then its flat rows). -/
def checkBlocked (cb : Dsig.Compiler.SlabCall.Circuit) (b : Wit) : Except String Unit := do
  let w := view b
  let rows := cb.base.allAndRows
  let bad := rows.filter (! rowOk w ·)
  if let some r := bad.head? then
    throw s!"{bad.length} of {rows.length} rows of the blocked program fail; the first: {describeRow w r}"

/-! ## Writing -/

def pushU64 (b : ByteArray) (x : UInt64) : ByteArray := Id.run do
  let mut b := b
  for k in [0:8] do b := b.push (x >>> (8 * k).toUInt64).toUInt8
  return b

/-- Runs of `(first word, values)`, a zero terminator, the 92 public words. -/
def vector (runs : List (Nat × Array UInt64)) (pub : Array UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (8 * (pub.size + 4 + runs.foldl (· + ·.2.size + 2) 0))
  for (first, vals) in runs do
    out := pushU64 (pushU64 out vals.size.toUInt64) first.toUInt64
    for v in vals do out := pushU64 out v
  out := pushU64 out 0
  for v in pub do out := pushU64 out v
  return out

def hexWord (w : Word) : String :=
  let d := "0123456789abcdef".toList
  String.ofList (w.toList.flatMap fun b => [d[b.toNat / 16]!, d[b.toNat % 16]!])

/-- The aggregate's inputs for the sidecar BLS proofs: the signing root (32 bytes), the
participation bits (SSZ `Bitvector[512]`, 64 bytes), the signature (96), the committee's aggregate
key (48), then its 512 keys (48 each) in committee order. -/
def blsInputs (u : Update) (c : Committee) : ByteArray :=
  let keys := (List.finRange 512).foldl (fun b i => b ++ ⟨(c.keys i).toArray⟩) ByteArray.empty
  ⟨(u.signingRoot mainnet).toArray⟩ ++ Quorum.encode u.bits ++ ⟨u.signature.toArray⟩ ++
    ⟨c.aggregate.toArray⟩ ++ keys

open Dsig.Sidecar in
/-- The sidecar BLS proofs' witnesses for an update signed by `c`: the epoch's 512 key copies
(`Bls.Key.Witness.epoch`), the certificate's copies over their decoded table with the
participation bits as inclusion bits, chained from the identity (`Bls.Cert.Witness.chain`), and
the pairing copy on the signature, the chain's end `apk` and `H = hashToG2 m dstPop`
(`Bls.PairingWitness.witness`), checked as `sidecar-emit` checks the Sepolia aggregate: every
copy satisfies its circuit and the chain ends at the participants' aggregate. -/
def blsWitnesses (u : Update) (c : Committee) : Except String (ByteArray × ByteArray × ByteArray) := do
  let keys := (List.finRange 512).map fun i => (c.keys i).toList
  let incl := (List.finRange 512).map fun i => u.bits i
  let some vs := Bls.Key.Witness.epoch keys | throw "a committee key does not decode"
  unless vs.size == 512 && vs.all (checksVanish Bls.Key.circuit) do
    throw "a key copy does not satisfy the key circuit"
  let (cs, S) := Bls.Cert.Witness.chain (Bls.Key.Witness.table vs) incl
  unless cs.size == 512 && cs.all (checksVanish Bls.Cert.circuit) do
    throw "a certificate copy does not satisfy the certificate circuit"
  unless ((participants c u.bits).mapM Dsig.Bls12381.decodeG1).map Dsig.Bls12381.aggregate == some S do
    throw "the certificate's chain does not end at the participants' aggregate"
  let .aff ax ay := S | throw "the participants' aggregate is the identity"
  let .aff hx hy := Dsig.Bls12381.hashToG2 (u.signingRoot mainnet).toList Dsig.Bls12381.dstPop
    | throw "H is the identity"
  let some pw := Bls.PairingWitness.witness u.signature ax ay hx hy | throw "the signature does not decode"
  unless checksVanish Bls.PairingCircuit.circuit pw do
    throw "the pairing copy does not satisfy the pairing circuit"
  return (Bls.Key.Witness.encodeAll vs, Bls.Key.Witness.encodeAll cs, encodeWitness pw)

/-- The updates of a recorded file with the stores the light client passes through. -/
def stores (j : Json) :
    Except String (Bootstrap × State × List (State × Update × State × Word × Committee)) := do
  let (b, c0) ← bootstrap (← field j "bootstrap")
  let items ← match j.getObjVal? "updates" with
    | .ok a => pure (← a.getArr?).toList
    | .error _ => pure (["update", "finality"].filterMap fun k => (j.getObjVal? k).toOption)
  let some s0 := bootCheck (b.header.beacon.root sha) b | throw "bootstrap rejected"
  let mut s := s0
  let mut out := #[]
  let mut known : Array Committee := #[c0]
  for i in items, n in [1:items.length + 1] do
    let (u, next) ← update i
    let some t := stepCheck s u | throw s!"update {n} rejected by stepCheck"
    let some r := signer s u | throw s!"update {n}: no signing committee"
    let some c := known.find? (fun c => c.root sha == r)
      | throw s!"update {n}: no recorded committee has the signer root"
    out := out.push (s, u, t, r, c)
    if let some c' := next then known := known.push c'
    s := t
  return (b, s0, out.toList)

def line (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/-- Emit the witnesses of the recorded file `path` into `dir`. With `fold`, only what the fold
reads (`NAME.boot.vec` and each `NAME.k.blocked.vec`), every Step check still run; otherwise also
each update's `NAME.k.vec`, `.bls` and BLS witnesses. -/
def emitFile (dir : System.FilePath) (cb : Dsig.Compiler.SlabCall.Circuit) (fold : Bool)
    (path : System.FilePath) : IO Unit := do
  let name := path.fileStem.getD "updates"
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let (bs, s0, steps) ← IO.ofExcept (stores j)
  let root := bs.header.beacon.root sha
  let wb ← IO.ofExcept (bootWitness bs s0)
  IO.ofExcept (checkBoot wb root s0)
  let bootPub := (bootCircuit.base.pubIoWords.toArray).map (wb.getD · 0)
  IO.FS.writeBinFile (dir / s!"{name}.boot.vec") (vector [(0, wb)] bootPub)
  line s!"{name} bootstrap: root {hexWord root}, slot {s0.slot}; bootRows, {bootInsts.length} compressions and the opened store hold"
  let mut prev : Option Wit := some wb
  for ((s, u, t, r, c), k) in steps.zipIdx do
    let fail (what : String) : IO Unit := throw (IO.userError s!"{name} update {k + 1}: {what}")
    let a ← IO.ofExcept (witness s t u r)
    IO.ofExcept (checkStep a u t)
    if let some p := prev then
      for i in [0:stateWords] do
        unless p.getD (sOut + i) 0 == a.getD (sIn + i) 0 do
          fail s!"input store word {i} is not the last output's"
    let b ← IO.ofExcept (blockedWitness a)
    if let .error e := checkBlocked cb b then fail s!"blocked program: {e}"
    let pub := (Array.range 92).map (a.getD · 0)
    unless (Array.range 92).all (fun i => b.getD i 0 == a.getD i 0) do
      fail "the blocked witness's public words differ"
    unless wordOf (view a) signerG == c.root sha do
      fail "the committee's root is not the published signer root"
    unless fold do
      IO.FS.writeBinFile (dir / s!"{name}.{k + 1}.vec") (vector [(0, a)] pub)
      IO.FS.writeBinFile (dir / s!"{name}.{k + 1}.bls") (blsInputs u c)
      let (kw, cw, pw) ← IO.ofExcept (blsWitnesses u c)
      IO.FS.writeBinFile (dir / s!"{name}.{k + 1}.keys.wit") kw
      IO.FS.writeBinFile (dir / s!"{name}.{k + 1}.cert.wit") cw
      IO.FS.writeBinFile (dir / s!"{name}.{k + 1}.pairing.wit") pw
    IO.FS.writeBinFile (dir / s!"{name}.{k + 1}.blocked.vec")
      (vector ((0, b.extract 0 shaBase) :: (List.range 196).map fun q =>
        (slotBase + 1024 * q, b.extract (slotBase + 1024 * q) (slotBase + 1024 * q + 936))) pub)
    line s!"{name} update {k + 1}: slot {s.slot} -> {t.slot}, signing root {hexWord (u.signingRoot mainnet)}, \
      {Quorum.count u.bits} participants; stepRows, 196 compressions, signing root, output store and \
      every row of the blocked program hold"
    prev := some a

end Dreggference.Finality.EthStepEmit

open Dreggference.Finality.EthStepEmit in
def main (args : List String) : IO UInt32 := do
  let (fold, args) := match args with
    | "--fold" :: rest => (true, rest)
    | _ => (false, args)
  let dir :: files := args
    | IO.eprintln "usage: eth-step-emit [--fold] OUT FILE..."; return 2
  let dir : System.FilePath := dir
  IO.FS.createDirAll dir
  let c := Dreggference.Finality.EthStep.stepCircuit dom e0
  IO.FS.writeBinFile (dir / "eth_step.slcl")
    (Dsig.Compiler.SlabCall.encode (Dsig.Compiler.SlabCall.ofSlabArx c))
  IO.FS.writeBinFile (dir / "eth_boot.slcl")
    (Dsig.Compiler.SlabCall.encode (Dsig.Compiler.SlabCall.ofSlabArx Dreggference.Finality.EthStep.bootCircuit))
  IO.println s!"stepCircuit: {c.base.numWords} words, {c.base.andRows.length} rows, {Dreggference.Finality.EthStep.stepInsts.length} compressions"
  let some cb := Dreggference.Finality.EthStep.stepBlocked dom e0
    | IO.eprintln "stepBlocked returned none"; return 1
  unless cb.calls.isEmpty do IO.eprintln "the blocked program has calls"; return 1
  IO.FS.writeBinFile (dir / "eth_step.slbc") (Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc cb.base)
  IO.println s!"stepBlocked: {cb.base.numWords} words, {cb.base.andRows.length} flat rows, {cb.base.blocks.length} block(s)"
  for f in files do emitFile dir cb fold f
  return 0
