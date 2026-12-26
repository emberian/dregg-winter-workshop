-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9BlockCircuit
import Dreggference.Evm.BlockStateEmit
import Dreggference.Evm.Weth9AccountKey

/-!
# `emit-evm-weth9-batch`: a batch of WETH9 transfers as one circuit, with its witness

`lake exe emit-evm-weth9-batch <outDir> <name> <transfers> <holders> <population>` makes a token with
`population` holders (addresses from Keccak-256 of a counter, balances from a fixed generator), its
storage trie holding every one of them at its real key, the token's account under seven full branches
of the state trie (the depth of a mainnet account; the digests beside its path are arbitrary words, as
no row reads what they hash), and `transfers` transfers among `holders` accounts, a fifth of which hold
nothing before. One transfer in fifty is to oneself, one in fifty moves zero, one in ten sends all
its sender holds; every holder takes part when there are at least half as many transfers.

`--node-fixture <outDir>` starts with the single reserve of the node's `Vault::new` and
sends 600 gwei to an absent holder. It also checks the emitted bytes with the account
receiver and writes `weth9_node.names` for comparison with the node's ledger.

It opens both tries once (`BlockStateEmit.blockShape`), computes the key as a receiver does from the
bytes (`Weth9BlockCircuit.receive`, timed; alone with `--receive <name>.key`), solves the witness lane by lane, checks every row and every
Keccak-f call, and writes `<name>.slcl` (the circuit), `.pub` (its seventeen public words), `.wit`,
`.key` (the receiver's bytes) and `.posted` (the posted words). It prints the permutation counts, and
beside them those of the same transfers opened and rewritten one path at a time (`pathPerms`).
-/

namespace Dreggference.Evm.Weth9BatchEmit
open Jaune Recording
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKey Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds
open Dreggference.Evm.BlockTrie Dreggference.Evm.BlockStor Dreggference.Evm.BlockState Dreggference.Evm.NodeTmpl
open Dreggference.Evm.BlockStateEmit Dreggference.Evm.BlockStateKey Dreggference.Evm.Weth9 Dreggference.Evm.Weth9BlockCircuit

/-! ## The world -/

/-- A step of the generator (SplitMix64). -/
def mix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

def account (i : Nat) : Address := (Osaka.big ((kec ("weth9 holder".toUTF8.data.toList ++ beBytes (i + 1))).drop 12)).toAddress

/-- WETH9 on mainnet. -/
def token : Address := (0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2 : Nat).toAddress

/-- A digest standing for a subtree beside the token's path. -/
def besides (d j : Nat) : Node := .stub (rlpBytes (kec [0x73, UInt8.ofNat d, UInt8.ofNat j]))

/-- The leaf of `key` holding `v` under `d` full branches. -/
def under : Nat → Nat → List Nat → Raw → Node
  | 0, _, key, v => .leaf key v
  | n + 1, d, j :: key, v =>
    .branch ((List.range 16).map fun i => if i = j then under n (d + 1) key v else besides d i)
  | _ + 1, _, [], v => .leaf [] v

structure World where
  /-- The storage trie before. -/
  S0 : Node
  T0 : Node
  /-- Each touched holder in posted order: its address, its balance before and after. -/
  held : Array (Address × Nat × Nat)
  /-- Sender, recipient (posted indices), amount. -/
  xs : Array (Nat × Nat × Nat)

def world (n h pop : Nat) : Except String World := do
  if h < 2 ∨ 2 * n < h then throw "holders: at least two, at most two for each transfer"
  let fresh := h / 5
  let old := h - fresh
  if pop < old then throw "the population is smaller than the holders who take part"
  let mut s : UInt64 := 20
  let mut bal : Array Nat := #[]
  for _ in [0:pop] do
    let (s', r) := mix s
    s := s'
    bal := bal.push ((r.toNat % 1000003 + 1) * 10 ^ (12 + r.toNat / 2 ^ 32 % 7))
  let mut S0 : Node := .empty
  for i in [0:pop] do
    let k := keyNibs (kec (balanceSlot (account i).toU256).toBytes)
    match S0.put k (rlpBytes (beBytes (bal.getD i 0))) with
    | some t => S0 := t
    | none => throw "a population insert failed"
  -- who takes part: `old` of the population, then `fresh` new accounts
  let who : Array Nat := (Array.range h).map fun i => if i < old then i * (pop / old) else pop + (i - old)
  let start : Array Nat := who.map fun i => bal.getD i 0
  let mut cur := start
  let mut xs : Array (Nat × Nat × Nat) := #[]
  for i in [0:n] do
    let (s1, r1) := mix s
    let (s2, r2) := mix s1
    let (s3, r3) := mix s2
    s := s3
    let mut a := if i < h / 2 then i else r1.toNat % h
    let mut b := if i < h / 2 then h / 2 + i else r2.toNat % h
    if i < h / 2 ∧ i + 1 = h / 2 ∧ h % 2 = 1 then b := h - 1
    for _ in [0:h] do
      if cur.getD a 0 = 0 then a := (a + 1) % h
    if a = b then b := (b + 1) % h
    let kind := r3.toNat % 50
    let have_ := cur.getD a 0
    if kind = 0 ∧ i ≥ h / 2 then b := a
    let amt := if kind = 1 then 0 else if kind < 7 then have_ else (r3.toNat / 64) % (have_ + 1)
    if a ≠ b then
      cur := (cur.set! a (have_ - amt)).set! b (cur.getD b 0 + amt)
    xs := xs.push (a, b, amt)
  -- posted order: those who hold something after, then those who do not (removals last, so that no
  -- insert needs a branch a removal has folded)
  let used := xs.foldl (fun (m : Array Bool) (a, b, _) => (m.set! a true).set! b true) (Array.replicate h false)
  let idx := (Array.range h).filter fun i => used.getD i false
  let order := idx.filter (fun i => cur.getD i 0 ≠ 0) ++ idx.filter (fun i => cur.getD i 0 = 0)
  let posOf := order.zipIdx.foldl (fun (m : Array Nat) (i, p) => m.set! i p) (Array.replicate h 0)
  let nonce := 1
  let balance := 2500000 * 10 ^ 18
  let leaf := acctVal nonce balance (rootOf S0) (kec code.data.toList)
  return { S0, T0 := under 7 0 (addrKey token) leaf
           held := order.map fun i => (account (who.getD i 0), start.getD i 0, cur.getD i 0)
           xs := xs.map fun (a, b, v) => (posOf.getD a 0, posOf.getD b 0, v) }

private def nodeReserve : Address := (0x1010101010101010101010101010101010101010 : Nat).toAddress

/-- The initial token account and transfer replayed by the node's atomic transaction test.
Both tries start with a single leaf. The transfer inserts the recipient's storage leaf. -/
def nodeWorld : World :=
  let reserve := nodeReserve
  let alice := (0xa1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1 : Nat).toAddress
  let supply := 1000000 * 10 ^ 9
  let amount := 600 * 10 ^ 9
  let S0 := Node.leaf (keyNibs (kec (balanceSlot reserve.toU256).toBytes)) (rlpBytes (beBytes supply))
  let T0 := Node.leaf (addrKey token) (acctVal 1 0 (rootOf S0) (kec code.data.toList))
  { S0, T0, held := #[(reserve, supply, supply - amount), (alice, 0, amount)], xs := #[(0, 1, amount)] }

/-- The posted words. -/
def posted (W : World) : Array UInt64 := Id.run do
  let m := W.held.size
  let n := W.xs.size
  let mut f : Array UInt64 := #[UInt64.ofNat (m + n * 2 ^ 32)]
  for (a, _, _) in W.held do f := f ++ ((limbs a.toNat).take 3).toArray
  for (a, b, v) in W.xs do f := (f.push (UInt64.ofNat (a + b * 2 ^ 32))) ++ (limbs v).toArray
  let len := chunkLen * chunksOf m n
  return f ++ Array.replicate (len - f.size) 0

/-! ## Counting permutations -/

def permsOf (bytes : Nat) : Nat := bytes / 136 + 1

/-- The permutations of hashing every node on `key`'s path once. -/
partial def pathPerms : Node → List Nat → Nat
  | .leaf p v, _ => permsOf (v.length + p.length / 2 + 4)
  | .ext p c, k => permsOf (p.length / 2 + 36) + pathPerms c (k.drop p.length)
  | .branch cs, j :: k =>
    let live := (cs.filter fun c => !c.isEmpty).length
    permsOf (33 * live + (16 - live) + 1 + 3) + pathPerms (cs.getD j .empty) k
  | _, _ => 0

/-- One transfer at a time: both paths and the account's opened and rewritten, two mapping slots, two
trie keys. -/
def onePerTransfer (W : World) : Nat :=
  let per := W.held.map fun (a, _, _) => pathPerms W.S0 (keyNibs (kec (balanceSlot a.toU256).toBytes))
  let acct := pathPerms W.T0 (addrKey token)
  W.xs.foldl (fun s (a, b, _) => s + 2 * (per.getD a 0) + 2 * (per.getD b 0) + 2 * acct + 4) 0

/-! ## The run -/

private def emitWorld (out name : String) (pop : Nat) (W : World) : IO UInt32 := do
  let n := W.xs.size
  let sl := W.held.map fun (a, v, v') => (balanceSlot a.toU256, v, v')
  let key := kec token.toBytes
  let pre ← match W.T0.get (keyNibs key) with
    | some (some v) => liftE "the token's account" (TrieAccount.decode v)
    | _ => throw (IO.userError "the token's path does not open")
  let b ← liftE "shape" (blockShape W.T0
    #[{ addr := token, key, pre := some pre, post := some (pre.nonce, pre.balance, pre.codeHash), slots := sl, stor := some W.S0 }])
  let bytes := encodePlan ⟨b.B, W.xs.toList.map fun (a, b, _) => (a, b)⟩
  let t ← IO.monoNanosNow
  let r ← IO.lazyPure fun _ => Weth9BlockCircuit.receive bytes
  let (P, L) ← match r with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"the receiver: {e}")
  let circ ← IO.lazyPure fun _ => batchOf P L
  let slcl ← IO.lazyPure fun _ => Dsig.Compiler.SlabCall.encode circ
  IO.println s!"{name}: {n} transfers among {P.m} holders of {pop}; the receiver's bytes {bytes.size}, its key in {← msSince t} ms, {slcl.size} SLCL bytes"
  if offsets P.B != offsets b.B then throw (IO.userError "the receiver's input offsets are not the emitter's")
  let inserted := (sl.filter fun (_, v, v') => v = 0 ∧ v' ≠ 0).size
  let removed := (sl.filter fun (_, v, v') => v ≠ 0 ∧ v' = 0).size
  IO.println s!"{name}: {inserted} leaves inserted, {removed} removed, {(W.xs.filter fun (a, b, _) => a = b).size} transfers to oneself, {(W.xs.filter fun (_, _, v) => v = 0).size} of zero"
  let f := posted W
  let hds := holeDigests P.B b
  let prew := (hds.flatMap fun (h, d) => ((leW d).zipIdx.map fun (v, k) => (h + k, v)).toArray) ++
    f.zipIdx.map fun (v, k) => ((wordAt L k).idx, v)
  let t ← IO.monoNanosNow
  let sv ← IO.lazyPure fun _ => solve circ L b.ins.words prew
  IO.println s!"{name}: witness of {sv.W.size} words in {← msSince t} ms; undefined {sv.undefined}, own rows failing {sv.badRows}, lane rows failing {sv.badLaneRows}, calls failing {sv.badCalls}"
  for m in sv.badTmpls.extract 0 8 do IO.println s!"  {m}"
  let pubW := (circ.base.pubIoWords.map fun i => sv.W.getD i 0).toArray
  -- the root after, from the whole tries: each write applied to the storage trie
  let S1 ← match setAll W.S0 (sl.toList.map fun (x, _, v') => (keyNibs (kec x.toBytes), cell v')) with
    | some t => pure t
    | none => throw (IO.userError "a write does not apply")
  let some T1 := W.T0.put (addrKey token) (acctVal pre.nonce pre.balance (rootOf S1) (kec code.data.toList))
    | throw (IO.userError "the account's write does not apply")
  let want := (leW (rootOf W.T0) ++ leW (rootOf T1) ++ limbs token.toNat).toArray
  let ok := pubW.size == 17 && pubW.extract 0 12 == want && pubW.getD 16 0 == UInt64.ofNat n &&
    sv.undefined == 0 && sv.badRows == 0 && sv.badLaneRows == 0 && sv.badCalls == 0
  IO.println s!"{name}: public words {if ok then "are" else "are NOT"} the roots before and after, the token and the count"
  let calls (p : Tmpl → Bool) : Nat := ((L.filter fun e => p e.t).map fun e => e.count * (e.c.calls.map (·.instances)).sum).sum
  let all := calls fun _ => true
  let one := onePerTransfer W
  IO.println s!"{name}: Keccak-f {all}: branches {calls fun | .br _ => true | _ => false}, extensions {calls fun | .ext _ => true | _ => false}, leaves {calls fun | .sleaf .. | .sleafS _ | .aleaf .. => true | _ => false}, mapping slots {calls fun | .mapkey _ => true | _ => false}, trie keys {calls fun | .skey | .akey => true | _ => false}, posted batch {calls fun | .raw _ => true | _ => false}; one path at a time {one}"
  IO.println s!"{name}: words {circ.base.numWords}, own rows {circ.base.andRows.length}, lane rows {(L.map fun e => e.count * e.c.base.andRows.length).sum}, templates {L.length}"
  unless ok do return 1
  IO.FS.createDirAll out
  IO.FS.writeBinFile s!"{out}/{name}.slcl" slcl
  IO.FS.writeBinFile s!"{out}/{name}.pub" (wordsBytes pubW)
  IO.FS.writeBinFile s!"{out}/{name}.wit" (wordsBytes sv.W)
  IO.FS.writeBinFile s!"{out}/{name}.key" bytes
  IO.FS.writeBinFile s!"{out}/{name}.posted" (wordsBytes f)
  return 0

def run (out name : String) (n h pop : Nat) : IO UInt32 := do
  emitWorld out name pop (← liftE "world" (world n h pop))

section
open Dsig.Compiler.SlabKeccak Dreggference.Evm.SolanaSquaredEvmAccount

private def readLimb (a : Vector (BitVec 64) 25) (i : Nat) : BitVec 64 :=
  a[i % 25]'(Nat.mod_lt _ (by decide))

/-- Return the entire state after each round. A function returning one limb
would recompute the preceding rounds at each lookup in compiled code. -/
private def cachedRounds (s : Nat → BitVec 64) : Nat → Vector (BitVec 64) 25
  | 0 => Vector.ofFn fun i => s i.val
  | k + 1 =>
    let prev := cachedRounds s k
    Vector.ofFn fun i => keccakRoundBV (rc12 k) (readLimb prev) i.val

private theorem cachedRounds_eq (s : Nat → BitVec 64) :
    ∀ k i, i < 25 → readLimb (cachedRounds s k) i = keccakRounds k s i
  | 0, i, hi => by
    simp only [readLimb, cachedRounds, Vector.getElem_ofFn, Nat.mod_eq_of_lt hi]
    rfl
  | k + 1, i, hi => by
    rw [keccakRounds_succ]
    simp only [readLimb, cachedRounds, Vector.getElem_ofFn, Nat.mod_eq_of_lt hi]
    exact keccakRoundBV_congr _ (cachedRounds_eq s k) i

def nodeCommit (K : Terms) (root : Raw) (seq : BitVec 64) : Dsig.Digest50 :=
  let s := readLimb (cachedRounds (limbOfBytes (padBlockByte (K.opening root seq) 0x1F)) 12)
  Dsig.Digest50.ofWords (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)

theorem nodeCommit_eq (K : Terms) (root : Raw) (seq : BitVec 64) :
    nodeCommit K root seq = K.commit root seq := by
  simp (disch := decide) only [nodeCommit, Terms.commit, sponge, turboShake256Block50Digest,
    turboShakeOut, keccakP12, cachedRounds_eq]

#assert_std_axioms nodeCommit_eq

/-- Read the files the node will read. Emit the full circuit pin followed by three
full/step-name pairs in order, for the key and the two state commitments. -/
def runNodeFixture (out : String) : IO UInt32 := do
  let rc ← emitWorld out "weth9_node" 1 nodeWorld
  unless rc == 0 do return rc
  let shape ← IO.FS.readBinFile s!"{out}/weth9_node.key"
  let slcl ← IO.FS.readBinFile s!"{out}/weth9_node.slcl"
  let pub ← IO.FS.readBinFile s!"{out}/weth9_node.pub"
  let _ ← liftE "node registration" (admitWeth9 shape slcl)
  let pin := circuitDigest slcl
  let K : Terms := { chain := 1, token, reserve := nodeReserve, asset := PanZk.Zkvm.SolanaSquared.native,
                     unit := 1000000000, unit_pos := by decide, circuit := some pin }
  let before := nodeCommit K (pub.extract 0 32).data.toList 0
  let after := nodeCommit K (pub.extract 32 64).data.toList 1
  let names := [pin, K.vk, stepName K.vk, before, stepName before, after, stepName after]
  IO.FS.writeBinFile s!"{out}/weth9_node.names" ⟨(names.flatMap Dsig.Digest50.toLeBytes).toArray⟩
  return 0
end

/-- The receiver alone, timed: the bytes of a `.key` file to the checked shape and its circuit. -/
def receiveFile (path : String) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile path
  let r ← timed "the shape, derived and checked" (fun _ => Weth9BlockCircuit.receive bytes) fun
    | .ok (P, L) => s!"{P.n} transfers, {P.m} holders, {L.length} templates"
    | .error e => e
  let .ok (P, L) := r | return 1
  let circ ← timed "its circuit" (fun _ => batchOf P L) fun c => s!"{c.base.numWords} words, {c.base.andRows.length} own rows"
  let _ ← timed "its SLCL encoding" (fun _ => Dsig.Compiler.SlabCall.encode circ) fun b => s!"{b.size} bytes"
  return 0

end Dreggference.Evm.Weth9BatchEmit
