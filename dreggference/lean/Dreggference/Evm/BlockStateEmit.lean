-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.BlockAccess
import Dreggference.Evm.BlockState
import Dreggference.Evm.Weth9Trie
import Dreggference.Evm.TrieCall
import Dreggference.Evm.SlabSolve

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

With an output directory it builds the circuit (`BlockState.stateCircuit`), computes its witness
from the input words (`SlabSolve.solve`, checked by `SlabSolve.checkB`) and writes it with its
Keccak permutations as coprocessor calls (`TrieCall.emitCalls`): `<outDir>/block_state_<n>.slcl`,
`.run`, `.pub` (the 8 public words: the roots before and after), `.sec` (its inputs). With a count
`n` it does so for the first `n` touched accounts alone (their writes only, so the root after is
not header `N`'s): the whole block's circuit is about 63,000 permutations, some 40 million words
before the Keccak lift, more than one build holds on this machine.
-/

namespace Dreggference.Evm.BlockStateEmit
open Jaune Recording
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieOpen Dreggference.Evm.BlockLeaf
open Dreggference.Evm.BlockStor Dreggference.Evm.BlockState Dreggference.Evm.TrieAcct
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl
open Dreggference.Finality Dreggference.Evm.TrieKey Dreggference.Evm.BlockTrie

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
    if inside.isEmpty && !forced.contains (pre ++ p) then return .ext p (← newHole c (pre ++ p))
    else return .ext p (← openAt forced base c (pre ++ p) inside)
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
    return .br (kidsOf kids.toList)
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
  | .ext p c => return .ext p (← toOT c)
  | .branch cs => do
    let js := (List.range 16).filter fun j => !(cs.getD j .empty).isEmpty
    let kids ← js.mapM fun j => return (j, ← toOT (cs.getD j .empty))
    pure (.br (kidsOf kids))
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
  | .ext p c => censusOT c + { exts := 1, perms := perms (TrieCircuit.segsLen (extSegsO p z4)) }
  | .br kids => censusKids kids + { branches := 1, perms := perms (TrieCircuit.segsLen (brSegsO (kids.idxs.map (·, z4)))) }
partial def censusKids : OKids → Census
  | .nil => {}
  | .cons _ t rest => censusOT t + censusKids rest
end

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
    ss := ss.push { key := kwOf (kec k.toBytes), o, len := lenOf v, len' := lenOf v', extra := false }
  for (path, value) in st.extras do
    let v ← decodeSlot value
    let (I', o) := I.put (List.replicate 4 0 ++ limbs v ++ List.replicate 8 0)
    I := I'
    ss := ss.push { key := kwOf (nibsBytes path), o, len := lenOf v, len' := lenOf v, extra := true }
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
  let B0 : BlockS := { tB, tA := tB, ho, accts := accts.toList, nIns := I.words.size }
  -- the trie after, on symbols
  let PA ← match setAll (tB.build symHole B0.lfB) B0.ws with
    | some n => pure n
    | none => throw "state trie: the writes meet a hole"
  let tA ← toOT PA
  let B : BlockS := { B0 with tA }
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
  match out with
  | none => pure ()
  | some o =>
    IO.FS.createDirAll o
    let circ := stateCircuit B
    IO.println s!"circuit: words {circ.numWords}, rows {circ.andRows.length}"
    let pubV : List (BitVec 64) := kwOf b.rootBefore ++ kwOf b.rootAfter
    let inputs := ((List.range 8).zip pubV) ++ ((List.range B.nIns).map fun k => (8 + k, (b.ins.words.getD k 0).toBitVec))
    match SlabSolve.solve circ [] inputs with
    | .error e => IO.println s!"witness: {e}"
    | .ok wit =>
      let okW := SlabSolve.checkB circ pubV (fun i => wit.getD i 0#64)
      IO.println s!"witness {if okW then "satisfies every row" else s!"FAILS at {SlabSolve.firstFailure circ pubV (fun i => wit.getD i 0#64)}"}"
      if okW then
        IO.FS.writeBinFile s!"{o}/block_state_{recs.size}.pub" (bytesOf (pubV.map (·.toNat.toUInt64)))
        IO.FS.writeBinFile s!"{o}/block_state_{recs.size}.sec" (bytesOf b.ins.words.toList)
        TrieCall.emitCalls o s!"block_state_{recs.size}" circ (8 + B.nIns)
  return if ok && (count.isSome || b.rootAfter = word32 r.postRoot) then 0 else 1

end Dreggference.Evm.BlockStateEmit

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] => Dreggference.Evm.BlockStateEmit.run dir none none
  | [dir, out] => Dreggference.Evm.BlockStateEmit.run dir (some out) none
  | [dir, out, k] => Dreggference.Evm.BlockStateEmit.run dir (some out) (some k.toNat!)
  | _ => IO.eprintln "usage: emit-evm-block-state <recording dir> [<outDir> [<accounts>]]"; return 2
