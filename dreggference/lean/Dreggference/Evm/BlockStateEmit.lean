-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockAccess
import Dreggference.Evm.BlockState
import Dreggference.Evm.Weth9Trie
import Dsig.Cost.Circuit
import Dsig.Emit.MlDsa.Spec

/-!
# `emit-evm-block-state`: a recorded block's state circuit

`lake exe emit-evm-block-state <recording dir> [<outDir>]` reads a block recorded by
`consensus/ethcap` (`Recording.load`), rebuilds the state trie under header `N - 1`'s state root
and the touched accounts' storage tries from the recorded nodes (`BlockAccess.trieOf`), and replays
the block with Jaune to its state after. From these it computes the block's state-circuit shape
(`BlockState.BlockS`):

* the trie before, opened at every touched account's key (`openAt`): the nodes on the touched
  paths, a hole for every other child (its digest an input), a leaf on a path that is not a
  touched key opened as an extra leaf (an absent key that lands on another key's leaf);
* the trie after, read off the symbolic trie before with every touched account's leaf after
  written (`TrieOpen.SymOk`'s symbols; `toOT`), so inserts, leaf splits and removals take
  whatever shape the writes give;
* the same for each touched account's storage trie, with its touched slots;
* every input word: addresses, nonces, balances, code hashes and storage roots before and after,
  slot words and their words before and after, the hole digests.

It evaluates `BlockS.ok` (the hypothesis of `BlockState.state_proved` and `block_state`), checks
the trie after the block is header `N`'s, and prints the shape's census (what the block needs:
leaves, extra leaves, inserts, removals, extensions) and its Keccak-f[1600] permutations.

It assigns every node its template lane (`assignLanes`) and prints the block's node-template
library: the distinct templates of each kind, their instances and Keccak-f permutations, the rows
of all instances and the terms of each template once, and the circuit's own rows (`BlockState.
stateCircuit`). With an output directory it writes the library as
`<outDir>/block_state_templates.tsv` (template, instances, words, rows, Keccak-f).
-/

namespace Dreggference.Evm.BlockStateEmit
open Jaune Recording
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieOpen Dreggference.Evm.BlockLeaf
open Dreggference.Evm.BlockStor Dreggference.Evm.BlockState Dreggference.Evm.TrieAcct
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl
open Dreggference.Finality Dreggference.Evm.TrieKey Dreggference.Evm.BlockTrie Dreggference.Evm.NodeTmpl

/-! ## Opening a trie at keys -/

structure OpenSt where
  /-- Each hole's digest, by number. -/
  holes : Array Raw := #[]
  /-- Each hole's nibble path. -/
  holePaths : Array (List Nat) := #[]
  /-- Each extra leaf: its key's nibbles and its value. -/
  extras : Array (List Nat × Raw) := #[]
  deriving Inhabited

abbrev OM := ExceptT String (StateM OpenSt)

def kidsOf : List (Nat × OT) → OKids
  | [] => .nil
  | (j, t) :: rest => .cons j t (kidsOf rest)

/-- The digest a parent holds of a child: a stub's, or the Keccak-256 of a node of 32 bytes or
more. -/
def refDigest (c : Node) : OM Raw :=
  match c with
  | .stub r => if r.length = 33 then pure (r.drop 1) else throw "a stub whose reference is not a digest"
  | n =>
    let e := n.enc
    if e.length < 32 then throw "an unopened child shorter than 32 bytes (embedded)" else pure (kec e)

def newHole (c : Node) (path : List Nat) : OM OT := do
  let d ← refDigest c
  let s ← get
  set { s with holes := s.holes.push d, holePaths := s.holePaths.push path }
  pure (.hole s.holes.size)

/-- Open `t` (at the nibble path `pre`) at the keys `keys` (the rest of each key, its leaf's
number), and at the nibble paths `forced` (siblings a removal folds into their parent); extra
leaves are numbered from `base`. -/
partial def openAt (forced : List (List Nat)) (base : Nat) (t : Node) (pre : List Nat)
    (keys : List (List Nat × Nat)) : OM OT := do
  match t with
  | .leaf p v =>
    match keys.find? (·.1 == p) with
    | some (_, i) => pure (.leaf i)
    | none =>
      let s ← get
      set { s with extras := s.extras.push (pre ++ p, v) }
      pure (.leaf (base + s.extras.size))
  | .ext p c =>
    let inside := keys.filterMap fun (k, i) => if p.isPrefixOf k then some (k.drop p.length, i) else none
    if inside.isEmpty && !forced.contains (pre ++ p) then return .ext 0 p (← newHole c (pre ++ p))
    else return .ext 0 p (← openAt forced base c (pre ++ p) inside)
  | .branch cs =>
    let mut kids : Array (Nat × OT) := #[]
    for j in [0:16] do
      let c := cs.getD j .empty
      if c.isEmpty then continue
      let sub := keys.filterMap fun (k, i) => match k with
        | n :: r => if n == j then some (r, i) else none
        | [] => none
      if sub.isEmpty && !forced.contains (pre ++ [j]) then kids := kids.push (j, ← newHole c (pre ++ [j]))
      else kids := kids.push (j, ← openAt forced base c (pre ++ [j]) sub)
    return .br 0 (kidsOf kids.toList)
  | .empty => throw "an empty node inside a trie"
  | .stub _ => throw s!"the path {pre} (a touched key's, or a sibling a removal folds) meets a node the recording does not hold; forced {forced}"

/-- The hole beside a key's path in the deepest branch of two children on it: what a removal at
the key folds into that branch's parent. -/
partial def foldStubs : Node → List Nat → List Nat
  | .branch cs, j :: k =>
    let deeper := foldStubs (cs.getD j .empty) k
    if !deeper.isEmpty then deeper
    else
      let live := (List.range 16).filter fun i => !(cs.getD i .empty).isEmpty
      if live.length == 2 then live.filterMap fun i =>
        if i != j then match cs.getD i .empty with
          | .stub r => some (Osaka.big r)
          | _ => none
        else none
      else []
  | .ext p c, k => if p.isPrefixOf k then foldStubs c (k.drop p.length) else []
  | _, _ => []

/-- The first write that meets a hole, with the trie it meets it in. -/
def firstFail (t : Node) : List (List Nat × Option Raw) → Option (Node × List Nat)
  | [] => none
  | (k, o) :: ws =>
    match setKey t k o with
    | some t' => firstFail t' ws
    | none => some (t, k)

/-- The opened trie the symbolic writes leave, as a tree: symbols back to holes and leaves. -/
partial def toOT : Node → Except String OT
  | .stub r => pure (.hole (Osaka.big r))
  | .leaf _ v => pure (.leaf (Osaka.big v / 2))
  | .ext p c => return .ext 0 p (← toOT c)
  | .branch cs => do
    let js := (List.range 16).filter fun j => !(cs.getD j .empty).isEmpty
    let kids ← js.mapM fun j => return (j, ← toOT (cs.getD j .empty))
    pure (.br 0 (kidsOf kids))
  | .empty => throw "an empty node inside the trie after"

/-- Open `T` at the keys (`keys`: each key's nibbles and leaf number, numbered below `base`) so
that the writes `ws` (on the symbols) go through: every sibling a removal folds is opened too. -/
partial def openLoop (T : Node) (keys : List (List Nat × Nat)) (base : Nat) (ws : List (List Nat × Option Raw))
    (forced : List (List Nat) := []) (fuel : Nat := 16) : Except String (OT × OpenSt) := do
  let (t, st) ← match (openAt forced base T [] keys).run.run {} with
    | (.ok t, st) => pure (t, st)
    | (.error e, _) => throw e
  let full : Array (List Nat) := (keys.map (·.1)).toArray ++ st.extras.map (·.1)
  let lf : Nat → Node := fun i => .leaf ((full.getD i []).drop (depthIn t i)) (beBytes (2 * i))
  match firstFail (t.build symHole lf) ws with
  | none => pure (t, st)
  | some (cur, k) =>
    let more := (foldStubs cur k).filterMap fun h => st.holePaths[h]?
    if more.isEmpty || fuel == 0 then throw "a write meets a hole that is not a sibling a removal folds"
    else openLoop T keys base ws (forced ++ more) (fuel - 1)

/-! ## Census -/

structure Census where
  branches : Nat := 0
  exts : Nat := 0
  leaves : Nat := 0
  holes : Nat := 0
  perms : Nat := 0
  deriving Inhabited

instance : Add Census := ⟨fun a b => ⟨a.branches + b.branches, a.exts + b.exts, a.leaves + b.leaves,
  a.holes + b.holes, a.perms + b.perms⟩⟩

def perms (len : Nat) : Nat := len / 136 + 1

mutual
/-- Nodes and the permutations hashing a tree's extensions and branches take. -/
partial def censusOT : OT → Census
  | .leaf _ => { leaves := 1 }
  | .hole _ => { holes := 1 }
  | .ext _ p c => censusOT c + { exts := 1, perms := perms (TrieCircuit.segsLen (extSegsO p z4)) }
  | .br _ kids => censusKids kids + { branches := 1, perms := perms (TrieCircuit.segsLen (brSegsO (kids.idxs.map (·, z4)))) }
partial def censusKids : OKids → Census
  | .nil => {}
  | .cons _ t rest => censusOT t + censusKids rest
end

/-! ## Topology and shape bytes

What a receiver must be sent to compute the circuit (`BlockState.stateCircuit` is a function of
`BlockS`): the opened trie before, each touched account's key and leaf shapes, each opened storage
trie before and its slots' keys and lengths. The trie after, the holes, the input offsets and every
lane follow from these by the emitter's own steps (`setAll` on symbols, `toOT`, `assignLanes`).
`Topo` counts a tree's nodes and edges and the bytes of a preorder encoding: one tag byte a node, a
branch's 16-bit mask, an extension's path length and nibbles packed two to a byte. -/

structure Topo where
  inner : Nat := 0
  leaves : Nat := 0
  holeEdges : Nat := 0
  nodeEdges : Nat := 0
  depthSum : Nat := 0
  bytes : Nat := 0
  deriving Inhabited

instance : Add Topo := ⟨fun a b => ⟨a.inner + b.inner, a.leaves + b.leaves, a.holeEdges + b.holeEdges,
  a.nodeEdges + b.nodeEdges, a.depthSum + b.depthSum, a.bytes + b.bytes⟩⟩

def edgeOf : OT → Topo
  | .hole _ => { holeEdges := 1 }
  | _ => { nodeEdges := 1 }

mutual
/-- A tree's counts, its top at depth `d` (extensions and branches above it). -/
partial def topoOT (d : Nat) : OT → Topo
  | .leaf _ => { leaves := 1, depthSum := d, bytes := 1 }
  | .hole _ => { bytes := 1 }
  | .ext _ p c => topoOT (d + 1) c + edgeOf c + { inner := 1, bytes := 2 + (p.length + 1) / 2 }
  | .br _ kids => topoKids (d + 1) kids + { inner := 1, bytes := 3 }
partial def topoKids (d : Nat) : OKids → Topo
  | .nil => {}
  | .cons _ t rest => topoOT d t + edgeOf t + topoKids d rest
end

def topoOpt : Option OT → Topo
  | some t => topoOT 0 t
  | none => {}

/-! ## Template lanes

Every extension and branch of every opened trie, every account and slot leaf and every key gets a
lane of its node template (`NodeTmpl.Tmpl`), counted per template; the counts are the block's
library (`BlockS.lib`). A subtree of a trie after the block that is the subtree before at the same
path (the same holes, and leaves the block keeps where they were) takes the lanes it had before, so
its digests are not hashed again. -/

structure LaneSt where
  lib : Array (Tmpl × Nat) := #[]

def LaneSt.next (s : LaneSt) (t : Tmpl) : LaneSt × Nat :=
  match s.lib.findIdx? (·.1 == t) with
  | some k => let n := (s.lib[k]!).2; ({ lib := s.lib.set! k (t, n + 1) }, n)
  | none => ({ lib := s.lib.push (t, 1) }, 0)

mutual
partial def eqOT : OT → OT → Bool
  | .leaf i, .leaf j => i == j
  | .hole h, .hole g => h == g
  | .ext _ p c, .ext _ q d => p == q && eqOT c d
  | .br _ ks, .br _ ls => eqKids ks ls
  | _, _ => false
partial def eqKids : OKids → OKids → Bool
  | .nil, .nil => true
  | .cons j t r, .cons k u q => j == k && eqOT t u && eqKids r q
  | _, _ => false
end

mutual
partial def indexOT (m : Std.HashMap (List Nat) OT) (pre : List Nat) (t : OT) : Std.HashMap (List Nat) OT :=
  let m := m.insert pre t
  match t with
  | .ext _ p c => indexOT m (pre ++ p) c
  | .br _ kids => indexKids m pre kids
  | _ => m
partial def indexKids (m : Std.HashMap (List Nat) OT) (pre : List Nat) : OKids → Std.HashMap (List Nat) OT
  | .nil => m
  | .cons j t rest => indexKids (indexOT m (pre ++ [j]) t) pre rest
end

mutual
/-- Lanes for a tree, taking the lanes of `before`'s subtree at the same path where it is the same
and its leaves are kept (`keep`). -/
partial def laneOT (before : Std.HashMap (List Nat) OT) (keep : Nat → Bool) (s : LaneSt) (pre : List Nat) (t : OT) :
    LaneSt × OT :=
  match before[pre]? with
  | some tb => if eqOT tb t && t.bots.all keep then (s, tb) else go
  | none => go
where
  go : LaneSt × OT :=
    match t with
    | .leaf i => (s, .leaf i)
    | .hole h => (s, .hole h)
    | .ext _ p c =>
      let (s, c) := laneOT before keep s (pre ++ p) c
      let (s, r) := s.next (.ext (hp p false).length)
      (s, .ext r p c)
    | .br _ kids =>
      let (s, ks) := laneKids before keep s pre kids
      let (s, r) := s.next (.br kids.idxs)
      (s, .br r ks)
partial def laneKids (before : Std.HashMap (List Nat) OT) (keep : Nat → Bool) (s : LaneSt) (pre : List Nat) :
    OKids → LaneSt × OKids
  | .nil => (s, .nil)
  | .cons j t rest =>
    let (s, t) := laneOT before keep s (pre ++ [j]) t
    let (s, rest) := laneKids before keep s pre rest
    (s, .cons j t rest)
end

/-- Lanes for the trie before, then the trie after. -/
def lanePair (s : LaneSt) (tB tA : Option OT) (keep : Nat → Bool) : LaneSt × Option OT × Option OT :=
  let (s, tB) := match tB with
    | some t => let (s, t) := laneOT {} (fun _ => false) s [] t; (s, some t)
    | none => (s, none)
  let idx := match tB with | some t => indexOT {} [] t | none => {}
  match tA with
  | some t => let (s, t) := laneOT idx keep s [] t; (s, tB, some t)
  | none => (s, tB, none)

def leafLen (p : List Nat) : Nat := (hp p true).length

/-- A storage trie's lanes: its tries, then each slot's key and leaves. -/
def laneStor (s : LaneSt) (T : StorS) : LaneSt × StorS := Id.run do
  let keep := fun i => (T.slot i).extra && T.pA i == T.pB i
  let (s, tB, tA) := lanePair s T.tB T.tA keep
  let mut s := s
  let mut ss : Array SlotS := #[]
  for S in T.slots, i in [0:T.slots.length] do
    let mut S := S
    if S.extra then
      let (s1, b) := s.next (sleafT (leafLen (T.pB i)) S.len S.sm); s := s1; S := { S with lB := b }
      if T.pA i != T.pB i then
        let (s1, a) := s.next (sleafT (leafLen (T.pA i)) S.len S.sm); s := s1; S := { S with lA := a }
    else
      let (s1, k) := s.next .skey; s := s1; S := { S with lk := k }
      if S.len != 0 then
        let (s1, b) := s.next (sleafT (leafLen (T.pB i)) S.len S.sm); s := s1; S := { S with lB := b }
      if S.len' != 0 then
        let (s1, a) := s.next (sleafT (leafLen (T.pA i)) S.len' S.sm'); s := s1; S := { S with lA := a }
    ss := ss.push S
  return (s, { T with tB, tA, slots := ss.toList })

/-- Every lane of the block, and its library. -/
def assignLanes (B : BlockS) : BlockS := Id.run do
  let keep := fun i => (B.acct i).extra && B.pA i == B.pB i
  let (s, tB, tA) := lanePair {} (some B.tB) (some B.tA) keep
  let mut s := s
  let mut as : Array AcctS := #[]
  for A in B.accts, i in [0:B.accts.length] do
    let mut A := A
    if A.extra then
      if let some (cn, cb) := A.pre then
        let (s1, b) := s.next (.aleaf (leafLen (B.pB i)) cn cb); s := s1; A := { A with lB := b }
        if B.pA i != B.pB i then
          let (s1, a) := s.next (.aleaf (leafLen (B.pA i)) cn cb); s := s1; A := { A with lA := a }
    else
      let (s1, k) := s.next .akey; s := s1; A := { A with lk := k }
      if let some T := A.sto then
        let (s1, T) := laneStor s T; s := s1; A := { A with sto := some T }
      if let some (cn, cb) := A.pre then
        let (s1, b) := s.next (.aleaf (leafLen (B.pB i)) cn cb); s := s1; A := { A with lB := b }
      if let some (cn, cb) := A.post then
        let (s1, a) := s.next (.aleaf (leafLen (B.pA i)) cn cb); s := s1; A := { A with lA := a }
    as := as.push A
  return { B with tB := tB.getD B.tB, tA := tA.getD B.tA, accts := as.toList, lib := s.lib.toList }

/-! ## The shape and its inputs -/

def kwOf (bs : Raw) : List (BitVec 64) := (Weth9Trie.leWords bs).map (·.toBitVec)

def nibsBytes (ns : List Nat) : Raw := packNibs ns

def limbs (n : Nat) : List UInt64 := Weth9Trie.limbs n
def leW (bs : Raw) : List UInt64 := Weth9Trie.leWords bs

/-- The minimal byte length of a word, zero for zero. -/
def lenOf (v : Nat) : Nat := (beBytes v).length

/-- One touched account as the replay gives it. -/
structure AcctRec where
  addr : Address
  key : Raw
  pre : Option TrieAccount
  post : Option (Nat × Nat × Nat)
  /-- Its storage root after, and its storage trie before when a slot is touched. -/
  slots : Array (U256 × Nat × Nat)
  stor : Option Node

/-- An input vector being filled. -/
structure Ins where
  words : Array UInt64 := #[]

def Ins.put (I : Ins) (ws : List UInt64) : Ins × Nat := (⟨I.words ++ ws.toArray⟩, I.words.size)

/-- A storage trie's shape and inputs: open it at the touched slots, write them on symbols, read
the trie after back. -/
def storShape (S0 : Node) (slots : Array (U256 × Nat × Nat)) (I : Ins) : Except String (StorS × Ins × Census) := do
  let keys := (slots.toList.zipIdx).map fun ((k, _, _), i) => (keyNibs (kec k.toBytes), i)
  let wsSym := (slots.toList.zipIdx).map fun ((k, _, v'), i) =>
    (keyNibs (kec k.toBytes), if lenOf v' = 0 then none else some (beBytes (2 * i + 1)))
  let (tB, st) ← match S0 with
    | .empty => pure (none, ({} : OpenSt))
    | S =>
      match openLoop S keys slots.size wsSym with
      | .ok (t, st) => pure (some t, st)
      | .error e => throw s!"storage before: {e}"
  -- inputs: each touched slot (slot word, before, after), each extra leaf (its word), the holes
  let mut I := I
  let mut ss : Array SlotS := #[]
  for (k, v, v') in slots do
    let (I', o) := I.put (limbs k.toNat ++ limbs v ++ limbs v' ++ List.replicate 4 0)
    I := I'
    ss := ss.push { key := kwOf (kec k.toBytes), o, len := lenOf v, len' := lenOf v', extra := false, sm := decide (0 < v) && decide (v < 128), sm' := decide (0 < v') && decide (v' < 128) }
  for (path, value) in st.extras do
    let v ← decodeSlot value
    let (I', o) := I.put (List.replicate 4 0 ++ limbs v ++ List.replicate 8 0)
    I := I'
    ss := ss.push { key := kwOf (nibsBytes path), o, len := lenOf v, len' := lenOf v, extra := true, sm := decide (0 < v) && decide (v < 128), sm' := decide (0 < v) && decide (v < 128) }
  let (I', ho) := I.put (st.holes.toList.flatMap leW)
  I := I'
  let T0 : StorS := { tB, tA := none, ho, slots := ss.toList }
  -- the trie after, on symbols
  let PB := optBuild symHole T0.lfB tB
  let PA ← match setAll PB T0.ws with
    | some n => pure n
    | none => throw "storage: the slot writes meet a hole"
  let tA ← match PA with
    | .empty => pure none
    | n => some <$> toOT n
  let T : StorS := { T0 with tA }
  let cB := match tB with | some t => censusOT t | none => {}
  let cA := match tA with | some t => censusOT t | none => {}
  pure (T, I, cB + cA)

/-- The real storage tries a storage shape spells, with the hole digests and the slot words. -/
def storReal (T : StorS) (holes : Nat → Raw) (vB vA : Nat → Nat) : Node × Node :=
  (optBuild (fun h => rlpBytes (holes h)) (fun i => .leaf (T.pB i) (rlpBytes (beBytes (vB i)))) T.tB,
   optBuild (fun h => rlpBytes (holes h)) (fun i => .leaf (T.pA i) (rlpBytes (beBytes (vA i)))) T.tA)

def bytesOf (ws : List UInt64) : ByteArray := ws.foldl (fun b (x : UInt64) =>
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (x.toNat / 256 ^ i))) b) ByteArray.empty

def natAt (I : Ins) (o : Nat) : Nat :=
  (List.range 4).foldr (fun k acc => acc * 2 ^ 64 + (I.words.getD (o + k) 0).toNat) 0

/-- The block's shape, inputs and census. -/
structure Built where
  B : BlockS
  ins : Ins
  census : Census
  storCensus : Census
  rootBefore : Raw
  rootAfter : Raw
  extrasA : Nat
  extrasS : Nat
  inserts : Nat
  removals : Nat

def blockShape (T0 : Node) (recs : Array AcctRec) : Except String Built := do
  let m := recs.size
  let keys := (recs.toList.zipIdx).map fun (a, i) => (keyNibs a.key, i)
  let wsSym := (recs.toList.zipIdx).map fun (a, i) =>
    (keyNibs a.key, if a.post.isSome then some (beBytes (2 * i + 1)) else none)
  let (tB, st) ← match openLoop T0 keys m wsSym with
    | .ok r => pure r
    | .error e => throw s!"state trie before: {e}"
  -- inputs: each account's 32 words, then storage tries, then the state trie's holes
  let mut I : Ins := {}
  let mut accts : Array AcctS := #[]
  for a in recs do
    let (n, b, c, s) := match a.pre with
      | some t => (t.nonce, t.balance, t.codeHash, t.storageRoot)
      | none => (0, 0, emptyCodeHash, 0)
    let (n', b', c') := a.post.getD (0, 0, emptyCodeHash)
    let (I', o) := I.put (limbs a.addr.toNat ++ limbs n ++ limbs b ++ leW (word32 c) ++ limbs n' ++ limbs b' ++
      leW (word32 c') ++ leW (word32 s))
    I := I'
    let A : AcctS :=
      { key := kwOf a.key
        o := o
        pre := a.pre.map (fun t => (Cls.of t.nonce, Cls.of t.balance))
        post := a.post.map (fun q => (Cls.of q.1, Cls.of q.2.1))
        why := if n' ≠ 0 then 0 else if b' ≠ 0 then 1 else 2
        extra := false
        sto := none }
    accts := accts.push A
  for (_, value) in st.extras do
    let t ← TrieAccount.decode value
    let (I', _) := I.put (List.replicate 4 0 ++ limbs t.nonce ++ limbs t.balance ++ leW (word32 t.codeHash) ++
      List.replicate 12 0 ++ leW (word32 t.storageRoot))
    I := I'
  for ((path, value), j) in st.extras.toList.zipIdx do
    let t ← TrieAccount.decode value
    let A : AcctS :=
      { key := kwOf (nibsBytes path)
        o := 32 * (m + j)
        pre := some (Cls.of t.nonce, Cls.of t.balance)
        post := some (Cls.of t.nonce, Cls.of t.balance)
        why := 0
        extra := true
        sto := none }
    accts := accts.push A
  -- storage tries
  let mut sc : Census := {}
  let mut extrasS := 0
  for a in recs, i in [0:m] do
    match a.stor with
    | none => pure ()
    | some S0 =>
      let (T, I', c) ← (storShape S0 a.slots I).mapError (s!"0x{a.addr.toHex}: " ++ ·)
      I := I'
      sc := sc + c
      extrasS := extrasS + (T.slots.filter (·.extra)).length
      accts := accts.set! i { accts[i]! with sto := some T }
  let (I', ho) := I.put (st.holes.toList.flatMap leW)
  I := I'
  let B0 : BlockS := { tB, tA := tB, ho, accts := accts.toList, nIns := I.words.size, lib := [] }
  -- the trie after, on symbols
  let PA ← match setAll (tB.build symHole B0.lfB) B0.ws with
    | some n => pure n
    | none => throw "state trie: the writes meet a hole"
  let tA ← toOT PA
  let B : BlockS := assignLanes { B0 with tA }
  -- the real tries, from the input words: their roots
  let holeD (o : Nat) (h : Nat) : Raw := (List.range 4).flatMap fun k =>
    (List.range 8).map fun j => UInt8.ofNat ((I.words.getD (o + 4 * h + k) 0).toNat / 256 ^ j)
  let valOfAcct (A : AcctS) (after : Bool) (sroot : Raw) : Raw :=
    let o := A.o
    if after && !A.extra then acctVal (natAt I (o + 16)) (natAt I (o + 20)) sroot (holeD (o + 24) 0)
    else acctVal (natAt I (o + 4)) (natAt I (o + 8)) sroot (holeD (o + 12) 0)
  let sroots := (List.range B.accts.length).map fun i =>
    let A := B.acct i
    match A.sto with
    | some T =>
      let (SB, SA) := storReal T (holeD T.ho) (fun j => natAt I ((T.slot j).o + 4))
        (fun j => if (T.slot j).extra then natAt I ((T.slot j).o + 4) else natAt I ((T.slot j).o + 8))
      (rootOf SB, rootOf SA)
    | none =>
      let s := if A.pre.isSome then holeD (A.o + 28) 0 else kec [0x80]
      (s, s)
  let PBr := B.tB.build (fun h => rlpBytes (holeD ho h)) fun i =>
    .leaf (B.pB i) (valOfAcct (B.acct i) false (sroots.getD i ([], [])).1)
  let PAr := B.tA.build (fun h => rlpBytes (holeD ho h)) fun i =>
    .leaf (B.pA i) (valOfAcct (B.acct i) true (sroots.getD i ([], [])).2)
  let inserts := (recs.filter fun a => a.pre.isNone && a.post.isSome).size
  let removals := (recs.filter fun a => a.pre.isSome && a.post.isNone).size
  let built : Built :=
    { B := B
      ins := I
      census := censusOT tB + censusOT tA
      storCensus := sc
      rootBefore := rootOf PBr
      rootAfter := rootOf PAr
      extrasA := st.extras.size
      extrasS := extrasS
      inserts := inserts
      removals := removals }
  pure built

/-- The recorded nodes, with each leaf and extension of `post` also as it stood one nibble lower,
before a removal folded it into its parent (a branch folds to the nibble it kept): the sibling a
removal folds is held then. -/
def unfolded (post all : Nodes) : Nodes := Id.run do
  let mut out := all
  for (_, enc) in post.toList do
    match Bytes.toRlpItem? enc.toList with
    | none => pure ()
    | some it =>
      match BlockAccess.ofItem {} it with
      | .ok (.leaf (_ :: p) v) =>
        let e := (Node.leaf p v).enc
        out := out.insert (Bytes.toNat (kec e)) (ByteArray.mk e.toArray)
      | .ok (.ext (_ :: p) c) =>
        if !p.isEmpty then
          let e := (Node.ext p c).enc
          out := out.insert (Bytes.toNat (kec e)) (ByteArray.mk e.toArray)
      | _ => pure ()
  return out

/-! ## The witness, lane by lane

The state circuit's witness is solved without unrolling its blocks: each template's definitions
are found once (`SlabCall.Circuit.schedule` from its input words), and each instance runs them on
its own lane when its input words are known; the block's own rows define the rest (links,
constants, the two digests of the empty string and of `0x80`). Every row is then checked: the own
rows, every instance's template rows on its lane, every Keccak-f call. -/

instance : Inhabited Entry := ⟨⟨.akey, 0, 0, ⟨default, []⟩, wv4 0, false⟩⟩

def rd (W : Array UInt64) : Nat → BitVec 64 := fun i => (W.getD i 0).toBitVec

def rowOk (r : SlabAndRow) (w : Nat → BitVec 64) : Bool :=
  ((r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w) == 0#64

/-- The word a row gives `dst`: as its defining row, or as its carry row. -/
def defVal (dst : Nat) (r : SlabAndRow) (w : Nat → BitVec 64) : Option (BitVec 64) :=
  if Dsig.Compiler.SlabCall.rowDefines dst r then some (Dsig.Compiler.SlabCall.rowVal dst r w)
  else
    let s := Dsig.Compiler.SlabCall.carryStep dst r
    if s.wf then some (s.exec w dst) else none

/-- Keccak-f[1600] on 25 lanes. -/
def kf (ins : List UInt64) : List UInt64 := (Dsig.Emit.MlDsa.keccakF ins.toArray).toList

/-- A template's definitions run on one lane's words. -/
def runLane (c : Dsig.Compiler.SlabCall.Circuit) (ds : List Dsig.Compiler.SlabCall.Def) (L : Array UInt64) :
    Array UInt64 := Id.run do
  let mut L := L
  for d in ds do
    match d with
    | .row dst idx | .carry dst idx =>
      if let some r := c.base.andRows[idx]? then
        if let some v := defVal dst r (rd L) then L := L.set! dst (UInt64.ofBitVec v)
    | .call k f i =>
      if let some b := c.calls[k]? then
        if let some fam := b.families[f]? then
          let outs := kf ((fam.inWords i).map fun j => L.getD j 0)
          for (o, v) in (fam.outWords i).zip outs do L := L.set! o v
    | _ => pure ()
  return L

structure Solved where
  W : Array UInt64
  undefined : Nat
  badRows : Nat
  badLaneRows : Nat
  badCalls : Nat
  badTmpls : Array String

def solve (circ : Dsig.Compiler.SlabCall.Circuit) (L : List Entry) (ins : Array UInt64) : Solved := Id.run do
  let n := circ.base.numWords
  let mut W : Array UInt64 := Array.replicate n 0
  let mut known : Array Bool := Array.replicate n false
  for i in [0:ins.size] do
    W := W.set! (8 + i) ins[i]!
    known := known.set! (8 + i) true
  let es := L.toArray
  let scheds := es.map fun e => e.c.schedule (List.range e.t.nIn)
  let mut pendL : Array (Nat × Nat) := #[]
  for k in [0:es.size] do
    for r in [0:es[k]!.count] do
      pendL := pendL.push (k, r)
  let rows := circ.base.andRows.toArray
  let mut pend : Array Nat := Array.range rows.size
  let mut progress := true
  while progress do
    progress := false
    let mut keep : Array Nat := #[]
    for idx in pend do
      let r := rows[idx]!
      match (Dsig.Compiler.SlabCall.rowWords r).filter (fun i => !known.getD i false) with
      | [] => pure ()
      | dst :: rest =>
        if rest.all (· == dst) then
          match defVal dst r (rd W) with
          | some v =>
            W := W.set! dst (UInt64.ofBitVec v)
            known := known.set! dst true
            progress := true
          | none => keep := keep.push idx
        else keep := keep.push idx
    pend := keep
    let mut keepL : Array (Nat × Nat) := #[]
    for (k, r) in pendL do
      let e := es[k]!
      let o := e.base + r * e.n
      if (List.range e.t.nIn).all fun j => known.getD (o + j) false then
        let L1 := runLane e.c scheds[k]! ((Array.range e.n).map fun j => W.getD (o + j) 0)
        for j in [0:e.n] do
          W := W.set! (o + j) (L1.getD j 0)
          known := known.set! (o + j) true
        progress := true
      else keepL := keepL.push (k, r)
    pendL := keepL
  let undefined := (known.filter (!·)).size
  let badRows := (rows.filter fun r => !rowOk r (rd W)).size
  let mut badLaneRows := 0
  let mut badTmpls : Array String := #[]
  for k in [0:es.size] do
    let e := es[k]!
    let mut bad := 0
    for r in [0:e.count] do
      let o := e.base + r * e.n
      let v : Nat → BitVec 64 := fun j => (W.getD (o + j) 0).toBitVec
      bad := bad + (e.c.base.andRows.filter fun row => !rowOk row v).length
    if bad > 0 then
      let cover := e.c.runOk PanZk.Keccak.KeccakCall.fns (List.range e.t.nIn) scheds[k]!
      badTmpls := badTmpls.push s!"{repr e.t}: {bad} rows over {e.count} instances; its definitions reach every word: {cover}"
    badLaneRows := badLaneRows + bad
  let mut badCalls := 0
  for b in circ.calls do
    for fam in b.families do
      for i in [0:fam.count] do
        if kf ((fam.inWords i).map fun j => W.getD j 0) != (fam.outWords i).map fun j => W.getD j 0 then
          badCalls := badCalls + 1
  return ⟨W, undefined, badRows, badLaneRows, badCalls, badTmpls⟩

def wordsBytes (ws : Array UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (8 * ws.size)
  for x in ws do
    for i in [0:8] do
      b := b.push (x >>> (8 * i).toUInt64).toUInt8
  return b

/-! ## The replay -/

def replay (r : Loaded) : IO (State × State) := do
  let st0 ← liftE "pre-state" (preState r)
  let block := r.block
  let mut p := Body.Prefix.init st0
  for op in T8n.preExecutionOperations block do
    p ← stepOrThrow block p op "pre-execution system call"
  let mut accepted := 0
  for raw in r.transactions, i in [0:r.transactions.size] do
    let tx ← match decodeRaw raw with
      | .ok tx => pure tx
      | .error e => throw (IO.userError s!"tx {i}: {e.render}")
    match FastRun.Transaction.runFast block p.state p.toBlockOutput tx accepted with
    | .error e => throw (IO.userError s!"tx {i}: {e.render}")
    | .ok (res, bout') =>
      p := Body.Prefix.ofBlockOutput res.state bout'
      accepted := accepted + 1
  for op in T8n.postExecutionOperations block accepted r.withdrawals none [] do
    p ← stepOrThrow block p op "withdrawals"
  if block.rules.header.requestsHash then
    for op in T8n.requestOperations block accepted do
      p ← stepOrThrow block p op "request calls"
  return (st0, p.state)

def run (dir : String) (out : Option String) (count : Option Nat) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let r ← load dir
  -- every recorded node, before and after: a sibling a removal folds may be held only by a proof after
  let nodes := unfolded (r.both.filter fun k _ => !r.pre.contains k) r.both
  let T0 ← liftE "state trie" (BlockAccess.trieOf nodes r.preRoot)
  let (st0, st1) ← replay r
  let mut recs : Array AcctRec := #[]
  for t in r.touched do
    let a := t.address
    let key := kec a.toBytes
    let pre ← match T0.get (keyNibs key) with
      | some (some v) => some <$> liftE s!"account 0x{a.toHex}" (TrieAccount.decode v)
      | some none => pure none
      | none => throw (IO.userError s!"account 0x{a.toHex}: its path meets a node the recording does not hold")
    let acc' := st1.get a
    let post := if decide acc'.isEmpty then none
      else some (acc'.nonce.toNat, acc'.balance.toNat, keccakNat acc'.code)
    let slots0 := t.slots.map fun k => (k, ((st0.get a).storage.get k).toNat, (acc'.storage.get k).toNat)
    -- removals last: an insert beside a removed key keeps its branch from folding
    let slots := slots0.filter (·.2.2 != 0) ++ slots0.filter (·.2.2 == 0)
    let stor ← if t.slots.isEmpty then pure none else
      match pre with
      | some ta => some <$> liftE s!"storage of 0x{a.toHex}" (BlockAccess.trieOf nodes ta.storageRoot)
      | none => pure (some .empty)
    let rec_ : AcctRec := { addr := a, key := key, pre := pre, post := post, slots := slots, stor := stor }
    recs := recs.push rec_
  -- accounts removed last
  recs := recs.filter (·.post.isSome) ++ recs.filter (·.post.isNone)
  -- a part: the first `count` accounts only (their writes alone; the root after is then not header N's)
  if let some k := count then recs := recs.extract 0 k
  IO.println s!"block {r.number}: {r.transactions.size} transactions; touched {recs.size} accounts, {(recs.foldl (fun n a => n + a.slots.size) 0)} slots; replayed in {(← IO.monoMsNow) - t0} ms"
  let b ← liftE "shape" (blockShape T0 recs)
  let B := b.B
  let ok := B.ok
  IO.println s!"BlockS.ok: {ok}"
  IO.println s!"the circuit's trie before {if b.rootBefore = word32 r.preRoot then "has" else "does NOT have"} header N-1's state root; after {if b.rootAfter = word32 r.postRoot then "has" else "does NOT have"} header N's"
  let c := b.census
  let s := b.storCensus
  let nSlots := recs.foldl (fun n a => n + a.slots.size) 0
  let nStor := (recs.filter (·.stor.isSome)).size
  let leafPerms := c.leaves + s.leaves
  let keyPerms := recs.size + nSlots
  IO.println s!"state trie, before and after: {c.branches} branches, {c.exts} extensions, {c.leaves} leaves, {c.holes} holes; {c.perms} permutations"
  IO.println s!"storage tries ({nStor}), before and after: {s.branches} branches, {s.exts} extensions, {s.leaves} leaves, {s.holes} holes; {s.perms} permutations"
  IO.println s!"what the block needs: {b.inserts} accounts inserted, {b.removals} removed, {b.extrasA} extra account leaves (keys landing on another account's leaf), {b.extrasS} extra slot leaves"
  IO.println s!"Keccak-f[1600]: nodes {c.perms + s.perms}, leaves about {leafPerms}, keys {keyPerms}, total about {c.perms + s.perms + leafPerms + keyPerms + 2}"
  IO.println s!"input words {B.nIns}, public words 8"
  -- the node templates
  let kind : Tmpl → String
    | .br _ => "branch" | .ext _ => "extension" | .aleaf .. => "account leaf"
    | .sleaf .. | .sleafS _ => "storage leaf" | .akey => "address key" | .skey => "slot key"
  let L := B.lanes
  let calls (e : Entry) : Nat := (e.c.calls.map fun b => b.instances).sum
  let terms (e : Entry) : Nat := (e.c.base.andRows.map Dsig.Cost.Circuit.rowTerms).sum
  let range (xs : List Nat) : String :=
    match xs.min?, xs.max? with
    | some a, some b => if a == b then s!"{a}" else s!"{a}..{b}"
    | _, _ => "-"
  IO.println s!"node templates: {L.length} distinct, {(L.map (·.count)).sum} instances; {(L.filter (!·.lifted)).length} not lifted"
  IO.println "  kind: templates, instances; per instance words, glue rows, Keccak-f calls; over all instances rows, words, calls; terms of each template once"
  for k in ["branch", "extension", "account leaf", "storage leaf", "address key", "slot key"] do
    let es := L.filter fun e => kind e.t == k
    IO.println s!"  {k}: {es.length}, {(es.map (·.count)).sum}; {range (es.map (·.n))}, {range (es.map (·.c.base.andRows.length))}, {range (es.map calls)}; {(es.map fun e => e.count * e.c.base.andRows.length).sum}, {(es.map fun e => e.count * e.n).sum}, {(es.map fun e => e.count * calls e).sum}; {(es.map terms).sum}"
  let proverRows := (L.map fun e => e.count * e.c.base.andRows.length).sum
  let tmplTerms := (L.map terms).sum
  let laneCalls := (L.map fun e => e.count * calls e).sum
  IO.println s!"template glue rows over all instances {proverRows}; lane words {laneWords L}; Keccak-f calls {laneCalls}; template terms, each template once {tmplTerms}"
  let circ := stateOf B L
  let flatTerms := (circ.base.andRows.map Dsig.Cost.Circuit.rowTerms).sum
  IO.println s!"the block's own rows (links, constants, small checks) {circ.base.andRows.length}, {flatTerms} terms; words {circ.base.numWords}"
  -- topology: links now, reads of the topology-free form, shape bytes
  let stors := B.accts.filterMap (·.sto)
  let tBs := topoOT 0 B.tB
  let tAs := topoOT 0 B.tA
  let sBs := (stors.map fun T => topoOpt T.tB).foldl (· + ·) {}
  let sAs := (stors.map fun T => topoOpt T.tA).foldl (· + ·) {}
  let all := tBs + tAs + sBs + sAs
  IO.println s!"topology, before and after, state and storage: {all.inner} extensions and branches, {all.leaves} leaves; child edges to holes {all.holeEdges}, to nodes {all.nodeEdges}; leaf depths summed {all.depthSum}"
  IO.println s!"  before: state {tBs.inner} inner, {tBs.leaves} leaves, depth sum {tBs.depthSum}; storage {sBs.inner} inner, {sBs.leaves} leaves, depth sum {sBs.depthSum}"
  IO.println s!"  after:  state {tAs.inner} inner, {tAs.leaves} leaves, depth sum {tAs.depthSum}, edges to nodes {tAs.nodeEdges}; storage {sAs.inner} inner, {sAs.leaves} leaves, depth sum {sAs.depthSum}, edges to nodes {sAs.nodeEdges}"
  let nTouched := B.touched.length
  let nSlotsT := (stors.map fun T => T.touched.length).sum
  let nExtraA := B.accts.length - nTouched
  let nExtraS := (stors.map fun T => T.slots.length - T.touched.length).sum
  let keyBytes := 32 * (nTouched + nSlotsT + nExtraA + nExtraS)
  let fieldBytes := 4 * (nTouched + nExtraA) + 2 * (nSlotsT + nExtraS)
  let libBytes := 5 * L.length
  let shapeBytes := tBs.bytes + sBs.bytes + keyBytes + fieldBytes + libBytes
  IO.println s!"shape data a receiver needs: {shapeBytes} bytes = trie before {tBs.bytes} + storage tries before {sBs.bytes} + keys {keyBytes} ({nTouched} accounts, {nSlotsT} slots, {nExtraA + nExtraS} extra leaves) + leaf shapes {fieldBytes} + library counts {libBytes}; the tries after, derived, would be {tAs.bytes + sAs.bytes}"
  let sh := Dsig.Cost.Circuit.Shape.ofCircuit circ
  let p := Dsig.Cost.Circuit.circuitIr
  IO.println s!"whole circuit: words {sh.words}, rows {sh.rows}, prover terms {sh.terms}, verifier terms {sh.verifierTerms}; Keccak-f calls {(circ.calls.map (·.instances)).sum}"
  IO.println s!"cost model ({p.calibration}): prover {Dsig.Cost.Circuit.proverPs p sh / 1000000000} ms without Keccak, verifier {Dsig.Cost.Circuit.verifierPs p sh / 1000000000} ms"
  let mut solvedOk := true
  if let some o := out then
    IO.FS.createDirAll o
    IO.FS.writeFile s!"{o}/block_state_templates.tsv" <| String.join <| L.map fun e =>
      s!"{repr e.t}\t{e.count}\t{e.n}\t{e.c.base.andRows.length}\t{calls e}\t{terms e}\n"
    let t1 ← IO.monoMsNow
    let sv := solve circ L b.ins.words
    IO.println s!"witness: {sv.W.size} words solved in {(← IO.monoMsNow) - t1} ms; undefined {sv.undefined}, own rows failing {sv.badRows}, lane rows failing {sv.badLaneRows}, calls failing {sv.badCalls}"
    for m in sv.badTmpls.extract 0 12 do IO.println s!"  {m}"
    let pubW := sv.W.extract 0 8
    let rootsOk := wordsBytes (pubW.extract 0 4) == ByteArray.mk b.rootBefore.toArray &&
      wordsBytes (pubW.extract 4 8) == ByteArray.mk b.rootAfter.toArray
    IO.println s!"public words: the roots before and after {if rootsOk then "are" else "are NOT"} the tries' roots"
    solvedOk := sv.undefined == 0 && sv.badRows == 0 && sv.badLaneRows == 0 && sv.badCalls == 0 && rootsOk
    if solvedOk then
      let slcl := Dsig.Compiler.SlabCall.encode circ
      IO.FS.writeBinFile s!"{o}/block_state.slcl" slcl
      IO.FS.writeBinFile s!"{o}/block_state.pub" (wordsBytes pubW)
      IO.FS.writeBinFile s!"{o}/block_state.wit" (wordsBytes sv.W)
      IO.println s!"wrote {o}/block_state.slcl ({slcl.size} bytes), .pub (8 words), .wit ({sv.W.size} words)"
  return if ok && solvedOk && (count.isSome || b.rootAfter = word32 r.postRoot) then 0 else 1

end Dreggference.Evm.BlockStateEmit

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] => Dreggference.Evm.BlockStateEmit.run dir none none
  | [dir, out] => Dreggference.Evm.BlockStateEmit.run dir (some out) none
  | [dir, out, k] => Dreggference.Evm.BlockStateEmit.run dir (some out) (some k.toNat!)
  | _ => IO.eprintln "usage: emit-evm-block-state <recording dir> [<outDir> [<accounts>]]"; return 2
