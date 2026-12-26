-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockState

/-!
# The state circuit's key as a function of the bytes a receiver is sent

`BlockState.state_proved` and `BlockStateTable.block_state_table` hold of `stateCircuit B` for
every shape `B` with `B.ok`. A receiver is sent bytes, not a `BlockS`: `receive` is everything it
computes from them, and the circuit it checks a proof against is `stateCircuit` of its result.

* `encode`: what is sent. The trie before as a preorder of tagged nodes (a leaf and its number, a
  hole, an extension and its nibbles, a branch and its sixteen-bit child mask); each leaf's key
  (32 bytes) and its shapes (one flags byte, the RLP classes of the nonce and balance before and
  after); each opened storage trie before and its slots' keys and lengths. Nothing else: no
  offsets, no trie after, no template lanes, no library.
* `decode`: the bytes back to the parts they carry; holes are numbered in preorder, as the opener
  numbers them.
* `place`: every input word's offset, from the counts: account `i` at `32 i`, then each opened
  storage trie's slots (16 words each) and hole words (4 each) in account order, then the state
  trie's hole words.
* `BlockS.setDepths`: each leaf's depth in the tries, one walk of each (before deriving the
  tries after, for the leaves' paths before, and again after).
* `afterOf`: the trie after, derived: the trie before on symbols (`TrieOpen.symHole`, `lfB`) with
  the block's writes (`BlockTrie.setAll`, inserts, splits and folds), read back as an opened trie
  (`toOT`). The same for each storage trie.
* `assignLanes`: each node's template lane and the library; a subtree after that is the subtree
  before at the same path takes its lanes, so it is hashed once.
* `receive`: decode, place, derive, assign, and then `BlockS.ok`, which checks on symbols that the
  writes take the trie before to the one derived (`TrieOpen.SymOk`). `receive_ok`: whatever it
  returns satisfies `BlockS.ok`, so the soundness theorems hold of `stateCircuit` of it with no
  shape a prover chooses beyond the bytes (`BlockStateTable.block_state_table_bytes`).
-/

namespace Dreggference.Evm.BlockStateKey
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieOpen Dreggference.Evm.TrieAcct
open Dreggference.Evm.BlockLeaf Dreggference.Evm.BlockTrie Dreggference.Evm.BlockStor
open Dreggference.Evm.NodeTmpl Dreggference.Evm.BlockState
open Dsig.Compiler.SlabDsl
set_option autoImplicit false

def kidsOf : List (Nat × OT) → OKids
  | [] => .nil
  | (j, t) :: rest => .cons j t (kidsOf rest)

/-! ## Writing -/

def putVar (b : ByteArray) (n : Nat) (fuel : Nat := 10) : ByteArray :=
  match fuel with
  | 0 => b
  | f + 1 => if n < 128 then b.push n.toUInt8 else putVar (b.push (n % 128 + 128).toUInt8) (n / 128) f

def putKey (b : ByteArray) (key : List (BitVec 64)) : ByteArray :=
  key.foldl (fun b x => (List.range 8).foldl (fun b j => b.push (x.toNat / 256 ^ j % 256).toUInt8) b) b

def clsByte : Cls → UInt8
  | .zero => 0
  | .small => 1
  | .long L => (L + 2).toUInt8

def putNibs (b : ByteArray) : List Nat → ByteArray
  | x :: y :: r => putNibs (b.push (16 * x + y).toUInt8) r
  | [x] => b.push (16 * x).toUInt8
  | [] => b

mutual
def putOT (b : ByteArray) : OT → ByteArray
  | .leaf i => putVar (b.push 0) i
  | .hole _ => b.push 1
  | .ext _ p c => putOT (putNibs ((b.push 2).push p.length.toUInt8) p) c
  | .br _ kids =>
    let m := (kids.idxs.map (2 ^ ·)).sum
    putKids ((b.push 3 |>.push (m % 256).toUInt8).push (m / 256).toUInt8) kids
def putKids (b : ByteArray) : OKids → ByteArray
  | .nil => b
  | .cons _ t rest => putKids (putOT b t) rest
end

def putOpt (b : ByteArray) : Option OT → ByteArray
  | some t => putOT b t
  | none => b.push 4

def putSlot (b : ByteArray) (S : SlotS) : ByteArray :=
  let b := putKey b S.key
  let b := b.push (S.len + (if S.sm then 64 else 0) + (if S.extra then 128 else 0)).toUInt8
  b.push (S.len' + (if S.sm' then 64 else 0)).toUInt8

def putAcct (b : ByteArray) (A : AcctS) : ByteArray :=
  let b := putKey b A.key
  let b := b.push ((if A.pre.isSome then 1 else 0) + (if A.post.isSome then 2 else 0) + 4 * (A.why % 4) +
    (if A.extra then 16 else 0) + (if A.sto.isSome then 32 else 0)).toUInt8
  let b := match A.pre with | some (n, x) => (b.push (clsByte n)).push (clsByte x) | none => b
  match A.post with | some (n, x) => (b.push (clsByte n)).push (clsByte x) | none => b

/-- **The bytes a receiver is sent** for the shape `B`: its accounts, its trie before, each opened
storage trie before with its slots. -/
def encode (B : BlockS) : ByteArray := Id.run do
  let mut b := putVar ByteArray.empty B.accts.length
  for A in B.accts do b := putAcct b A
  b := putOT b B.tB
  for A in B.accts do
    if let some T := A.sto then
      b := putVar (putOpt b T.tB) T.slots.length
      for S in T.slots do b := putSlot b S
  return b

/-! ## Reading -/

structure Cur where
  pos : Nat := 0
  holes : Nat := 0

abbrev Rd := ReaderT ByteArray (StateT Cur (Except String))

def getByte : Rd Nat := do
  let bs ← read
  let c ← get
  match bs[c.pos]? with
  | some x => set { c with pos := c.pos + 1 }; pure x.toNat
  | none => throw s!"the bytes end at {c.pos}"

def getVar : Nat → Rd Nat
  | 0 => throw "a number longer than ten bytes"
  | f + 1 => do
    let x ← getByte
    if x < 128 then pure x else return x - 128 + 128 * (← getVar f)

def getKey : Rd (List (BitVec 64)) :=
  (List.range 4).mapM fun _ => do
    let bs ← (List.range 8).mapM fun _ => getByte
    pure (BitVec.ofNat 64 ((List.range 8).foldr (fun j acc => acc + bs.getD j 0 * 256 ^ j) 0))

def clsOf (x : Nat) : Cls := if x = 0 then .zero else if x = 1 then .small else .long (x - 2)

def getNibs (l : Nat) : Rd (List Nat) := do
  let bs ← (List.range ((l + 1) / 2)).mapM fun _ => getByte
  pure (((bs.flatMap fun x => [x / 16, x % 16])).take l)

def newHole : Rd Nat := do
  let c ← get
  set { c with holes := c.holes + 1 }
  pure c.holes

/-- An opened trie in preorder; each node takes at least one byte, so `fuel` is the bytes' length. -/
def getOT : Nat → Rd OT
  | 0 => throw "a trie deeper than its bytes"
  | f + 1 => do
    match ← getByte with
    | 0 => return .leaf (← getVar 10)
    | 1 => return .hole (← newHole)
    | 2 => do
      let l ← getByte
      let p ← getNibs l
      return .ext 0 p (← getOT f)
    | 3 => do
      let m ← getByte
      let m := m + 256 * (← getByte)
      let ks ← ((List.range 16).filter (m.testBit ·)).mapM fun j => return (j, ← getOT f)
      return .br 0 (kidsOf ks)
    | x => throw s!"a node tag {x}"

/-- A trie whose holes are numbered from zero. -/
def getTree (opt : Bool) : Rd (Option OT) := do
  let bs ← read
  let c ← get
  if opt && bs[c.pos]? == some 4 then
    set { c with pos := c.pos + 1 }
    return none
  set { c with holes := 0 }
  return some (← getOT bs.size)

def getSlot : Rd SlotS := do
  let key ← getKey
  let a ← getByte
  let b ← getByte
  pure { key, o := 0, len := a % 64, len' := b % 64, extra := a ≥ 128, sm := a / 64 % 2 == 1, sm' := b / 64 % 2 == 1 }

def getAcct : Rd AcctS := do
  let key ← getKey
  let f ← getByte
  let pre ← if f % 2 == 1 then (return some (clsOf (← getByte), clsOf (← getByte))) else pure none
  let post ← if f / 2 % 2 == 1 then (return some (clsOf (← getByte), clsOf (← getByte))) else pure none
  pure { key, o := 0, pre, post, why := f / 4 % 4, extra := f / 16 % 2 == 1,
         sto := if f / 32 % 2 == 1 then some ⟨none, none, []⟩ else none }

/-- **The parts the bytes carry**: the accounts with their shapes, the trie before, each storage
trie before with its slots; offsets, tries after and lanes are not yet there. -/
def decode (bs : ByteArray) : Except String BlockS := do
  let go : Rd BlockS := do
    let n ← getVar 10
    let accts ← (List.range n).mapM fun _ => getAcct
    let some tB ← getTree false | throw "no trie before"
    let accts ← accts.mapM fun A => match A.sto with
      | none => pure A
      | some _ => do
        let tB ← getTree true
        let k ← getVar 10
        let slots ← (List.range k).mapM fun _ => getSlot
        pure { A with sto := some ⟨tB, none, slots⟩ }
    if (← get).pos != bs.size then throw "bytes after the shape"
    pure { tB, tA := tB, accts, nIns := 0, lib := [] }
  (go.run bs |>.run {}).map (·.1)

/-! ## What the receiver derives -/

/-- **Every input word's offset**: account `i` at `32 i`; then, in account order, each opened
storage trie's slots (16 words each: slot word, word before, word after, four spare). A hole has
no input words: its words are the port of its parent's lane (`labelHoles`). -/
def place (B : BlockS) : BlockS := Id.run do
  let n := B.accts.length
  let mut cur := 32 * n
  let mut as : Array AcctS := #[]
  for A in B.accts, i in [0:n] do
    let mut A := { A with o := 32 * i }
    if let some T := A.sto then
      let mut ss : Array SlotS := #[]
      for S in T.slots do
        ss := ss.push { S with o := cur }
        cur := cur + 16
      A := { A with sto := some { T with slots := ss.toList } }
    as := as.push A
  return { B with accts := as.toList, nIns := cur }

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

/-- **The trie after**: the trie before on symbols with the writes, read back. -/
def afterOf (PB : Node) (ws : List (List Nat × Option Raw)) : Except String (Option OT) :=
  match setAll PB ws with
  | none => throw "the writes meet a hole"
  | some .empty => pure none
  | some n => some <$> toOT n

def derive (B : BlockS) : Except String BlockS := do
  let accts ← B.accts.mapM fun A => match A.sto with
    | none => pure A
    | some T => do
      let tA ← (afterOf (optBuild symHole T.lfB T.tB) T.ws).mapError (s!"a storage trie: " ++ ·)
      pure { A with sto := some { T with tA } }
  let some tA ← afterOf (B.tB.build symHole B.lfB) B.ws | throw "the state trie after is empty"
  pure { B with accts, tA }

/-! ## Template lanes -/

/-- The templates met so far with their counts, and where each stands. -/
structure LaneSt where
  lib : Array (Tmpl × Nat) := #[]
  at_ : Std.HashMap Tmpl Nat := {}
  slotKeys : Std.HashMap (List (BitVec 64)) Nat := {}

def LaneSt.next (s : LaneSt) (t : Tmpl) : LaneSt × Nat :=
  match s.at_[t]? with
  | some k => let n := (s.lib.getD k (t, 0)).2; ({ s with lib := s.lib.set! k (t, n + 1) }, n)
  | none => ({ s with lib := s.lib.push (t, 1), at_ := s.at_.insert t s.lib.size }, 0)

/-- The slot hash is independent of the account. Reuse only its lane, keyed by
the entire digest in the received shape. Each use still links all four slot
words to that lane and checks the digest (`skeyUse`). Distinct preimages of
a common digest cannot share a witness. Values and trie paths stay separate. -/
def LaneSt.slotKeyLane (s : LaneSt) (key : List (BitVec 64)) : LaneSt × Nat :=
  match s.slotKeys[key]? with
  | some i => (s, i)
  | none =>
    let (s, i) := s.next .skey
    ({ s with slotKeys := s.slotKeys.insert key i }, i)

-- Intervening templates must preserve the index. A different final limb is a distinct key.
#guard (let (s, a) := ({} : LaneSt).slotKeyLane [1, 2, 3, 4]
        let (s, _) := s.next .akey
        let (s, b) := s.slotKeyLane [1, 2, 3, 5]
        let (s, c) := s.slotKeyLane [1, 2, 3, 4]
        (a, b, c, s.lib.toList) == (0, 1, 0, [(.skey, 2), (.akey, 1)]))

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
  let T' : StorS := { T with tB, tA }
  let mut s := s
  let mut ss : Array SlotS := #[]
  for S in T.slots, i in [0:T.slots.length] do
    let mut S := S
    if S.extra then
      let (s1, b) := s.next (sleafT (leafLen (T'.pB i)) S.len S.sm); s := s1; S := { S with lB := b }
      if T'.pA i != T'.pB i then
        let (s1, a) := s.next (sleafT (leafLen (T'.pA i)) S.len S.sm); s := s1; S := { S with lA := a }
    else
      let (s1, k) := s.slotKeyLane S.key; s := s1; S := { S with lk := k }
      if S.len != 0 then
        let (s1, b) := s.next (sleafT (leafLen (T'.pB i)) S.len S.sm); s := s1; S := { S with lB := b }
      if S.len' != 0 then
        let (s1, a) := s.next (sleafT (leafLen (T'.pA i)) S.len' S.sm'); s := s1; S := { S with lA := a }
    ss := ss.push S
  return (s, { T' with slots := ss.toList })

/-- **Every lane of the block, and its library**: the two constant digests first, then the trie
before and after, then each account's key, storage and leaves. -/
def assignLanes (B : BlockS) : BlockS := Id.run do
  let s : LaneSt := {}
  let (s, _) := s.next (.lit [])
  let (s, _) := s.next (.lit [0x80])
  let keep := fun i => (B.acct i).extra && B.pA i == B.pB i
  let (s, tB, tA) := lanePair s (some B.tB) (some B.tA) keep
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

/-! ## Holes at their parents' ports

A hole's label is its first witness word (`TrieOpen.holeV`). The receiver labels each hole by the
child port of its parent's lane in the trie before, so the hole's digest is a word of that lane
and ties to it with no row (`NodeTmpl.linkNe`); the trie after names the same words. -/

mutual
/-- Each hole's port word, by its number. -/
def portsOT (L : List Entry) (m : Std.HashMap Nat Nat) : OT → Std.HashMap Nat Nat
  | .leaf _ => m
  | .hole _ => m
  | .ext r p c =>
    let l := (hp p false).length
    let m := match c, lane L (.ext l) r with
      | .hole h, some (o, _) => m.insert h (o + pwN l)
      | _, _ => m
    portsOT L m c
  | .br r kids => portsKids L (lane L (.br kids.idxs) r) 0 m kids
def portsKids (L : List Entry) (ln : Option (Nat × WVec 4)) (k : Nat) (m : Std.HashMap Nat Nat) :
    OKids → Std.HashMap Nat Nat
  | .nil => m
  | .cons _ t rest =>
    let m := match t, ln with
      | .hole h, some (o, _) => m.insert h (o + 4 * k)
      | _, _ => m
    portsKids L ln (k + 1) (portsOT L m t) rest
end

mutual
def labelOT (f : Nat → Nat) : OT → OT
  | .leaf i => .leaf i
  | .hole h => .hole (f h)
  | .ext r p c => .ext r p (labelOT f c)
  | .br r kids => .br r (labelKids f kids)
def labelKids (f : Nat → Nat) : OKids → OKids
  | .nil => .nil
  | .cons j t rest => .cons j (labelOT f t) (labelKids f rest)
end

/-- The tries before and after with each hole labelled by its port in the trie before. -/
def labelPair (L : List Entry) (tB tA : Option OT) : Option OT × Option OT :=
  let m := match tB with | some t => portsOT L {} t | none => {}
  let f := fun h => m.getD h h
  (tB.map (labelOT f), tA.map (labelOT f))

def labelHoles (L : List Entry) (B : BlockS) : BlockS :=
  let (tB, tA) := labelPair L (some B.tB) (some B.tA)
  { B with tB := tB.getD B.tB, tA := tA.getD B.tA,
           accts := B.accts.map fun A => match A.sto with
             | some T => let (tB, tA) := labelPair L T.tB T.tA; { A with sto := some { T with tB, tA } }
             | none => A }

/-! ## The receiver -/

/-- Use one layout for the emitter and the receiver. Frequently used templates
come first because `NodeTmpl.lane` walks the library to find them. -/
def layoutLanes (extra : BlockS → List (Tmpl × Nat)) (B : BlockS) : BlockS :=
  let B := assignLanes B
  { B with lib := (B.lib ++ extra B).mergeSort fun a b => b.2 ≤ a.2 }

/-- Derive the shape and its template lanes from the received bytes.
Include any additional templates in the same frequency ordering. -/
def receiveWith (extra : BlockS → List (Tmpl × Nat)) (bs : ByteArray) : Except String (BlockS × List Entry) := do
  let B ← decode bs
  let B ← derive (place B).setDepths
  let B := layoutLanes extra B.setDepths
  let L := B.lanes
  let B := labelHoles L B
  if B.okWith L then pure (B, L) else throw "BlockS.ok does not hold of the derived shape"

def receive (bs : ByteArray) : Except String (BlockS × List Entry) := receiveWith (fun _ => []) bs

/-- The receiver's circuit: `stateOf B L` of what it derives from the bytes. -/
def stateKey (bs : ByteArray) : Except String Dsig.Compiler.SlabCall.Circuit :=
  (fun (B, L) => stateOf B L) <$> receive bs

/-- **What the receiver derives satisfies `BlockS.ok`**, and its lanes are the shape's, so
`stateKey` is `stateCircuit` of it. -/
theorem receiveWith_ok {extra : BlockS → List (Tmpl × Nat)} {bs : ByteArray} {B : BlockS} {L : List Entry}
    (h : receiveWith extra bs = .ok (B, L)) : B.ok = true ∧ L = B.lanes := by
  unfold receiveWith at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · next hok =>
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hok, rfl⟩
      · cases h

theorem receive_ok {bs : ByteArray} {B : BlockS} {L : List Entry} (h : receive bs = .ok (B, L)) :
    B.ok = true ∧ L = B.lanes := receiveWith_ok h

#assert_std_axioms receiveWith_ok receive_ok

/-- The input offsets of a shape, to compare the emitter's inputs with the receiver's. -/
def offsets (B : BlockS) : List Nat :=
  [B.nIns] ++ B.accts.flatMap fun A => A.o :: match A.sto with
    | some T => T.slots.map (·.o)
    | none => []

end Dreggference.Evm.BlockStateKey
