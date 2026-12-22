-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Wires

/-!
# The SolanaSquared step book

One run takes a state's four-word root (`rootOf`) to another by a tape of items the prover supplies: `tick`, `deposit`,
`upgrade`, and an execution as `begin`, any `write`s, `leg`s and `exit`s, `end`. An item is one lane of its region; it
opens the records it changes against the tree's root, checks them, and calls the region of the next item with the new
roots and counters (`Cx`) and the running digests of what it leaves to others (`Ac`).

**What the book checks itself**: each opening and each new root; that what an execution moves in lamports and in one other
asset comes to nothing; that no balance goes below zero; that the transaction was not done; that it is the transaction of
the accounts it touches; that no mint is of lamports; that the vault holds what leaves.

**What it leaves as claims**: a claim is a digest of a statement somebody else must check (`Meaning`, in `Sound`):
accepted evidence for writes, a mint's asset id, a change of key and its floor, and a leg whose proof is not one the book
reads. A leg may instead carry a one-time signature under the account's key, which `sig` checks here
(`SigOk`). **A run without claims asks nothing further of its verifier.**

The public outputs are the number of actions and the digests of the claims, of the deposits taken in and of the exits.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-! ## One-time signatures

A key is the root of a tree of `2^keyDepth` one-time keys; the account's nonce says which one signs. A one-time key is the
digest of 256 pairs of hashes, one pair a bit of the message; a signature shows the preimage of one of each pair. -/

def keyDepth : Nat := 10

/-- The message without its lowest bit. -/
def shr1 (m : Dg) : Dg :=
  ⟨m.a >>> 1 ||| m.b <<< 63, m.b >>> 1 ||| m.c <<< 63, m.c >>> 1 ||| m.d <<< 63, m.d >>> 1⟩

/-- The one-time key that the pairs `(preimage, other hash)` open on the bits of `m`, on from `acc`. -/
def openKey (H : Comp) : List (Dg × Dg) → Dg → Dg → Dg
  | [], _, acc => acc
  | (x, y) :: l, m, acc =>
    openKey H l (shr1 m) (if m.a.getLsbD 0 then H (H acc y) (H x Dg.zero) else H (H acc (H x Dg.zero)) y)

/-- `ps` and `path` sign `m` with key number `i` of `vk`. -/
def SigOk (H : Comp) (Q : Asked) (vk : Dg) (i : Nat) (m : Dg) (ps : List (Dg × Dg)) (path : List Dg) : Prop :=
  ps.length = 256 ∧ path.length = keyDepth ∧ Path H Q path i (openKey H ps m Dg.zero) vk

/-! ## Digests the book makes -/

/-- What a transaction asks of a key's account: the transaction, the account, the commitment after, what moves. -/
def callOf (tx key com : Dg) (d0 a d1 : Word) : List Dg := [tx, key, com, ⟨d0, a, d1, 0#64⟩]

/-- The statement of a leg, for the instance `inst`. -/
def legOf (tx key com : Dg) (d0 a d1 : Word) (before vk inst : Dg) (nonce slot : Word) : List Dg :=
  callOf tx key com d0 a d1 ++ [before, vk, inst, ⟨1#64, nonce, slot, 0#64⟩]

def assetOfL (key : Dg) (a : Word) : List Dg := [key, ⟨2#64, a, 0#64, 0#64⟩]
/-- A change of key; the digest it is done under. -/
def handoverOf (key vk : Dg) (nonce : Word) : List Dg := [key, vk, ⟨3#64, nonce, 0#64, 0#64⟩]
/-- The present key agrees to the change `u`. -/
def consentOf (old u : Dg) : List Dg := [old, u, ⟨4#64, 0#64, 0#64, 0#64⟩]
def floorOf (floor vk : Dg) : List Dg := [floor, vk, ⟨5#64, 0#64, 0#64, 0#64⟩]
def evEnd (fee slot : Word) : Dg := ⟨9#64, fee, slot, 0#64⟩

/-! ## Movements -/

/-- The balances of `port` after `d0` lamports and `d1` of `a` moved in; `a = 0`: lamports alone. -/
def PortAdd (p : Dg) (d0 a d1 : Word) (q : Dg) : Prop :=
  Small d0 ∧ q.b = p.b + d0 ∧ q.b.toNat < lim ∧
    ((a = 0#64 ∧ q.c = p.c ∧ q.d = p.d ∧ q.a = if p.a = 2#64 then 2#64 else 1#64) ∨
      (a ≠ 0#64 ∧ (p.a ≠ 2#64 ∨ p.c = a) ∧ Small d1 ∧ q.a = 2#64 ∧ q.c = a ∧ q.d = p.d + d1 ∧ q.d.toNat < lim))

/-- The running sum of an execution's one asset beside lamports, with `v` of `a` more. -/
def FlowAdd (fa fv a v fa' fv' : Word) : Prop :=
  ((a = 0#64 ∨ v = 0#64) ∧ fa' = fa ∧ fv' = fv) ∨
    (a ≠ 0#64 ∧ (fa = 0#64 ∨ fa = a) ∧ Small v ∧ Small fv' ∧ fa' = a ∧ fv' = fv + v)

/-! ## The run -/

/-- What passes from item to item. Between actions `op` is `0`; in an execution `1`, and `2` once it has a leg. -/
structure Cx where
  acc : Dg
  done : Dg
  reg : Dg
  inst : Dg
  tx : Dg
  /-- The digest so far of the accounts the execution touched, and of its evidence. -/
  nm : Dg
  ev : Dg
  vault : Word
  fees : Word
  inbox : Word
  slot : Word
  bond : Word
  /-- What the execution moved so far: lamports, and the other asset and how much of it. -/
  fn : Word
  fa : Word
  fv : Word
  op : Word
  /-- `1` once the execution has a write. -/
  wr : Word

/-- What one item leaves: claims, deposits taken in, exits. -/
structure Left where
  claims : List Dg := []
  deposits : List (Dg × Word) := []
  exits : List (Dg × Word) := []
  /-- How many actions ended. -/
  acts : Nat := 0

def Left.add (x y : Left) : Left := ⟨x.claims ++ y.claims, x.deposits ++ y.deposits, x.exits ++ y.exits, x.acts + y.acts⟩

/-- A record of a Solana account or mint. -/
def solRec (k x m : Dg) : List Dg := [k, x, m, Dg.zero, Dg.zero, Dg.zero]

/-- What the record block `m` holds of its other asset, with its sign: a mint owes. -/
def tokenOf (m : Dg) : Word := if m.a = 3#64 then 0#64 - m.d else m.d

/-- A block a write may leave: a Solana account without tokens, one with, or a mint. -/
def WriteOk (m : Dg) : Prop :=
  m.b.toNat < lim ∧ m.d.toNat < lim ∧ ((m.a = 1#64 ∧ m.c = 0#64 ∧ m.d = 0#64) ∨ ((m.a = 2#64 ∨ m.a = 3#64) ∧ m.c ≠ 0#64))

variable (H : Comp) (Q : Asked)

/-- A leaf of the tree with root `r` at place `i` is `v`, and with `w` there the root is `r'`. -/
def Put (i : Nat) (v w r r' : Dg) : Prop :=
  ∃ sibs : List Dg, sibs.length = depth ∧ Path H Q sibs i v r ∧ Path H Q sibs i w r'

/-- One item, by its region. -/
inductive Step : Nat → Cx → Left → Cx → Prop where
  | tick (c : Cx) (idle : c.op = 0#64) (room : c.slot + 1#64 ≠ 0#64) :
      Step 4 c { acts := 1 } { c with slot := c.slot + 1#64 }
  | deposit (c : Cx) (k vk m fl cm pt pt' acc' : Dg) (n : Word) (idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64)
      (tag : m.a = tagPlain ∨ m.a = tagFloor) (amount : n.toNat < lim) (paid : PortAdd pt n 0#64 0#64 pt')
      (held : (c.vault + n).toNat < lim)
      (old : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt]) (new : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt'])
      (put : Put H Q (slotOf k) (chain H [k, vk, m, fl, cm, pt]) (chain H [k, vk, m, fl, cm, pt']) c.acc acc') :
      Step 5 c { deposits := [(k, n)], acts := 1 } { c with acc := acc', inbox := c.inbox + 1#64, vault := c.vault + n }
  | begin (c : Cx) (tx salt : Dg) (idle : c.op = 0#64) (hn : ChainIn H Q Dg.zero [salt]) (he : ChainIn H Q Dg.zero [tx]) :
      Step 6 c {} { c with tx, nm := chain H [salt], ev := chain H [tx], fn := 0#64, fa := 0#64, fv := 0#64, op := 1#64, wr := 0#64 }
  | write (c : Cx) (k x m x' m' acc' : Dg) (there : Bool) (fn' fa₁ fv₁ fa' fv' : Word) (first : c.op = 1#64)
      (kind : there = true → m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64) (gone : there = false → m = Dg.zero) (ok : WriteOk m')
      (lamports : Small (m'.b - m.b) ∧ fn' = c.fn + (m'.b - m.b) ∧ Small fn')
      (out : FlowAdd c.fa c.fv m.c (0#64 - tokenOf m) fa₁ fv₁) (in_ : FlowAdd fa₁ fv₁ m'.c (tokenOf m') fa' fv')
      (old : ChainIn H Q Dg.zero (solRec k x m)) (new : ChainIn H Q Dg.zero (solRec k x' m'))
      (put : Put H Q (slotOf k) (if there then chain H (solRec k x m) else Dg.zero) (chain H (solRec k x' m')) c.acc acc')
      (hw : ChainIn H Q Dg.zero [if there then chain H (solRec k x m) else Dg.zero, chain H (solRec k x' m')])
      (ha : ChainIn H Q Dg.zero (assetOfL k m'.c)) (hn : Q c.nm k)
      (he : ChainIn H Q c.ev [⟨6#64, 0#64, 0#64, 0#64⟩,
        chain H [if there then chain H (solRec k x m) else Dg.zero, chain H (solRec k x' m')]]) :
      Step 7 c { claims := if m'.a = 3#64 then [chain H (assetOfL k m'.c)] else [] }
        { c with acc := acc', nm := H c.nm k, fn := fn', fa := fa', fv := fv', wr := 1#64
                 ev := chainFrom H c.ev [⟨6#64, 0#64, 0#64, 0#64⟩,
                  chain H [if there then chain H (solRec k x m) else Dg.zero, chain H (solRec k x' m')]] }
  | leg (c : Cx) (k vk m fl cm pt cm' pt' acc' : Dg) (d0 a d1 fn' fa' fv' : Word) (signed : Bool) (opened : c.op ≠ 0#64)
      (tag : m.a = tagPlain ∨ m.a = tagFloor) (room : m.b + 1#64 ≠ 0#64) (moved : PortAdd pt d0 a d1 pt')
      (lamports : fn' = c.fn + d0 ∧ Small fn') (flow : FlowAdd c.fa c.fv a d1 fa' fv')
      (old : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt])
      (new : ChainIn H Q Dg.zero [k, vk, ⟨m.a, m.b + 1#64, m.c, m.d⟩, fl, cm', pt'])
      (put : Put H Q (slotOf k) (chain H [k, vk, m, fl, cm, pt]) (chain H [k, vk, ⟨m.a, m.b + 1#64, m.c, m.d⟩, fl, cm', pt']) c.acc acc')
      (hl : ChainIn H Q Dg.zero (legOf c.tx k cm' d0 a d1 cm vk c.inst m.b c.slot)) (hn : Q c.nm k)
      (he : ChainIn H Q c.ev [⟨7#64, 0#64, 0#64, 0#64⟩, chain H (callOf c.tx k cm' d0 a d1)])
      (sig : signed = true → ∃ ps path, SigOk H Q vk m.b.toNat (chain H (legOf c.tx k cm' d0 a d1 cm vk c.inst m.b c.slot)) ps path) :
      Step 8 c { claims := if signed then [] else [chain H (legOf c.tx k cm' d0 a d1 cm vk c.inst m.b c.slot)] }
        { c with acc := acc', nm := H c.nm k, fn := fn', fa := fa', fv := fv', op := 2#64
                 ev := chainFrom H c.ev [⟨7#64, 0#64, 0#64, 0#64⟩, chain H (callOf c.tx k cm' d0 a d1)] }
  | exit (c : Cx) (to : Dg) (n : Word) (opened : c.op ≠ 0#64) (amount : n.toNat < lim) (small : Small (c.fn + n))
      (held : (c.vault - n).toNat < lim) (he : ChainIn H Q c.ev [⟨8#64, n, 0#64, 0#64⟩, Dg.zero]) :
      Step 9 c { exits := [(to, n)] }
        { c with vault := c.vault - n, fn := c.fn + n, ev := chainFrom H c.ev [⟨8#64, n, 0#64, 0#64⟩, Dg.zero] }
  | finish (c : Cx) (fee : Word) (done' : Dg) (opened : c.op ≠ 0#64) (some_ : c.op = 2#64 ∨ c.wr = 1#64) (amount : fee.toNat < lim)
      (native : c.fn + fee = 0#64) (other : c.fv = 0#64) (fees : (c.fees + fee).toNat < lim) (named : c.nm = c.tx)
      (put : Put H Q (slotOf c.tx) Dg.zero c.tx c.done done') (he : Q c.ev (evEnd fee c.slot)) :
      Step 10 c { claims := if c.wr = 1#64 then [H c.ev (evEnd fee c.slot)] else [], acts := 1 }
        { c with done := done', fees := c.fees + fee, op := 0#64 }
  | upgrade (c : Cx) (k vk m fl cm pt vk' acc' done' r : Dg) (idle : c.op = 0#64)
      (tag : m.a = tagPlain ∨ m.a = tagFloor) (room : m.b + 1#64 ≠ 0#64) (some_ : vk' ≠ Dg.zero)
      (known : Put H Q (slotOf vk') vk' vk' c.reg r)
      (old : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt])
      (new : ChainIn H Q Dg.zero [k, vk', ⟨m.a, m.b + 1#64, m.c, m.d⟩, fl, cm, pt])
      (put : Put H Q (slotOf k) (chain H [k, vk, m, fl, cm, pt]) (chain H [k, vk', ⟨m.a, m.b + 1#64, m.c, m.d⟩, fl, cm, pt]) c.acc acc')
      (hu : ChainIn H Q Dg.zero (handoverOf k vk' m.b)) (hc : ChainIn H Q Dg.zero (consentOf vk (chain H (handoverOf k vk' m.b))))
      (hf : ChainIn H Q Dg.zero (floorOf fl vk'))
      (putDone : Put H Q (slotOf (chain H (handoverOf k vk' m.b))) Dg.zero (chain H (handoverOf k vk' m.b)) c.done done') :
      Step 11 c { claims := chain H (consentOf vk (chain H (handoverOf k vk' m.b))) ::
          (if m.a = tagFloor then [chain H (floorOf fl vk')] else []), acts := 1 }
        { c with acc := acc', done := done' }

/-- The blocks of the root of `c`: the trees and counters, then the registry, then what L1 holds. -/
def accBlocks (c : Cx) : List Dg := [c.acc, c.done, ⟨c.fees, c.inbox, 0#64, 0#64⟩]
def topBlocks (c : Cx) : List Dg := [chain H (accBlocks c), c.reg, ⟨c.vault, c.slot, c.bond, 0#64⟩]

/-- From an item to the end of the tape: what was left, and the last root. -/
inductive Run : Nat → Cx → Left → Dg → Prop where
  | halt (c : Cx) (idle : c.op = 0#64) (h₁ : ChainIn H Q Dg.zero (accBlocks c)) (h₂ : ChainIn H Q Dg.zero (topBlocks H c)) :
      Run 3 c {} (chain H (topBlocks H c))
  | more {k k' : Nat} {c c' : Cx} {x y : Left} {r : Dg} (step : Step H Q k c x c') (rest : Run k' c' y r) : Run k c (x.add y) r

/-! ## The running digests and the return -/

structure Ac where
  claims : Dg
  deposits : Dg
  exits : Dg
  acts : Word

def inBlocks (l : List (Dg × Word)) : List Dg := l.flatMap fun x => [x.1, ⟨1#64, x.2, 0#64, 0#64⟩]
def outBlocks (l : List (Dg × Word)) : List Dg := l.flatMap fun x => [x.1, ⟨2#64, x.2, 0#64, 0#64⟩]

/-- The digests after `x`. -/
def Ac.after (a : Ac) (x : Left) : Ac :=
  ⟨chainFrom H a.claims x.claims, chainFrom H a.deposits (inBlocks x.deposits), chainFrom H a.exits (outBlocks x.exits),
    a.acts + w64 x.acts⟩

structure Ac.In (a : Ac) (x : Left) : Prop where
  claims : ChainIn H Q a.claims x.claims
  deposits : ChainIn H Q a.deposits (inBlocks x.deposits)
  exits : ChainIn H Q a.exits (outBlocks x.exits)

def Ac.words (a : Ac) : List Word := a.acts :: (a.claims.words ++ (a.deposits.words ++ a.exits.words))

/-- The contract of an item's region. -/
def Item (k : Nat) (mem : Heap) (c : Cx) (a : Ac) (ret : Word) : Prop :=
  ∃ (x : Left) (r : Dg), Run H Q k c x r ∧ a.In H Q x ∧ recAt mem (mem ret).1 = r ∧
    (List.range 13).map (spineWord mem (mem ret).2) = (a.after H x).words

theorem Item.next {k k' : Nat} {mem : Heap} {c c' : Cx} {a a' : Ac} {x : Left} {ret : Word} (step : Step H Q k c x c')
    (ha : a.In H Q x) (e : a' = a.after H x) (h : Item H Q k' mem c' a' ret) : Item H Q k mem c a ret := by
  obtain ⟨y, r, run, hin, hr, hw⟩ := h
  subst e
  refine ⟨x.add y, r, .more step run, ⟨ChainIn.append.2 ⟨ha.claims, hin.claims⟩, ?_, ?_⟩, hr, ?_⟩
  · simp only [Left.add, inBlocks, List.flatMap_append]; exact ChainIn.append.2 ⟨ha.deposits, hin.deposits⟩
  · simp only [Left.add, outBlocks, List.flatMap_append]; exact ChainIn.append.2 ⟨ha.exits, hin.exits⟩
  · rw [hw]
    simp only [Ac.after, Left.add, inBlocks, outBlocks, List.flatMap_append, chainFrom_append, w64, BitVec.ofNat_add, BitVec.add_assoc]

/-! ## Carried words -/

def dgAt (cs : List Word) (i : Nat) : Dg := ⟨cs.getD i 0#64, cs.getD (i + 1) 0#64, cs.getD (i + 2) 0#64, cs.getD (i + 3) 0#64⟩

def ncarry : Nat := 51

def Cx.of (cs : List Word) : Cx where
  acc := dgAt cs 0
  done := dgAt cs 4
  reg := dgAt cs 8
  inst := dgAt cs 12
  tx := dgAt cs 16
  nm := dgAt cs 20
  ev := dgAt cs 24
  vault := cs.getD 40 0#64
  fees := cs.getD 41 0#64
  inbox := cs.getD 42 0#64
  slot := cs.getD 43 0#64
  bond := cs.getD 44 0#64
  fn := cs.getD 45 0#64
  fa := cs.getD 46 0#64
  fv := cs.getD 47 0#64
  op := cs.getD 48 0#64
  wr := cs.getD 49 0#64

def Ac.of (cs : List Word) : Ac := ⟨dgAt cs 28, dgAt cs 32, dgAt cs 36, cs.getD 50 0#64⟩

/-- The wires of `Cx` and `Ac`. -/
structure CW where
  acc : DW
  done : DW
  reg : DW
  inst : DW
  tx : DW
  nm : DW
  ev : DW
  claims : DW
  deposits : DW
  exits : DW
  vault : W .u64
  fees : W .u64
  inbox : W .u64
  slot : W .u64
  bond : W .u64
  fn : W .u64
  fa : W .u64
  fv : W .u64
  op : W .u64
  wr : W .u64
  acts : W .u64

def CW.wires (c : CW) : List (W .u64) :=
  c.acc.wires ++ c.done.wires ++ c.reg.wires ++ c.inst.wires ++ c.tx.wires ++ c.nm.wires ++ c.ev.wires ++ c.claims.wires ++
    c.deposits.wires ++ c.exits.wires ++
    [c.vault, c.fees, c.inbox, c.slot, c.bond, c.fn, c.fa, c.fv, c.op, c.wr, c.acts]

def CW.cx (V : Nat → Word) (c : CW) : Cx where
  acc := c.acc.v V
  done := c.done.v V
  reg := c.reg.v V
  inst := c.inst.v V
  tx := c.tx.v V
  nm := c.nm.v V
  ev := c.ev.v V
  vault := V c.vault.id
  fees := V c.fees.id
  inbox := V c.inbox.id
  slot := V c.slot.id
  bond := V c.bond.id
  fn := V c.fn.id
  fa := V c.fa.id
  fv := V c.fv.id
  op := V c.op.id
  wr := V c.wr.id

def CW.ac (V : Nat → Word) (c : CW) : Ac := ⟨c.claims.v V, c.deposits.v V, c.exits.v V, V c.acts.id⟩

def dwAt (i : Nat) : DW := ⟨⟨i⟩, ⟨i + 1⟩, ⟨i + 2⟩, ⟨i + 3⟩⟩

/-- Where a region finds them. -/
def cw : CW where
  acc := dwAt 2
  done := dwAt 6
  reg := dwAt 10
  inst := dwAt 14
  tx := dwAt 18
  nm := dwAt 22
  ev := dwAt 26
  claims := dwAt 30
  deposits := dwAt 34
  exits := dwAt 38
  vault := ⟨42⟩
  fees := ⟨43⟩
  inbox := ⟨44⟩
  slot := ⟨45⟩
  bond := ⟨46⟩
  fn := ⟨47⟩
  fa := ⟨48⟩
  fv := ⟨49⟩
  op := ⟨50⟩
  wr := ⟨51⟩
  acts := ⟨52⟩

/-- The digests before a step of the tree and after it, under the same siblings. -/
def Climbs (idx : Nat) (n : Nat) (v w r r' : Dg) : Prop :=
  ∃ sibs : List Dg, sibs.length = n ∧ Path H Q sibs idx v r ∧ Path H Q sibs idx w r'

/-- `n` pairs of a signature left, on the message `m` from `acc`. -/
def SigLeft (n : Nat) (m acc vk : Dg) (i : Nat) : Prop :=
  ∃ ps path, ps.length = n ∧ path.length = keyDepth ∧ Path H Q path i (openKey H ps m acc) vk

/-! ## The programs -/

/-- Call the region of the next item, whose tag is the first word of cell `p`; its own cells follow. The regions below
`3` are not items. -/
def jumpM (p : W .u64) (c : CW) : SemM (W .u64) := do
  let t ← consReadW p.toConsPtr
  let two ← constW 2#64
  requireLtW two t.1
  let q ← addKW p 2#64
  callW t.1 q q c.wires

/-- Call `climb` from the siblings at `sib`, and return the two roots. -/
def climbM (sib idx : W .u64) (levels : Word) (v w : DW) : SemM (DW × DW) := do
  let one ← constW 1#64
  let n ← constW levels
  let p ← callW one sib n (idx :: (v.wires ++ w.wires))
  let r ← consReadW p.toConsPtr
  let x ← readD r.1
  let y ← readD r.2
  pure (x, y)

/-- Replace the leaf `v` of the tree with root `r` at the place of `key` by `w`: the new root. -/
def putM (sib : W .u64) (key : DW) (v w r : DW) : SemM DW := do
  let hi ← shlW key.a 32
  let idx ← shrW hi 32
  let x ← climbM sib idx (BitVec.ofNat 64 depth) v w
  sameD x.1 r
  pure x.2

/-- `PortAdd`. -/
def portM (p : DW) (d0 a d1 zero : W .u64) : SemM DW := do
  let one ← constW 1#64
  let two ← constW 2#64
  let az ← a === zero
  let isTwo ← p.a === two
  let notTwo ← ~w isTwo
  let e ← p.c === a
  let ok₁ ← az ||w notTwo
  let ok ← ok₁ ||w e
  requireW ok
  smallM d0
  let b ← p.b +w d0
  amountM b
  let v ← muxW az zero d1
  smallM v
  let d ← p.d +w v
  amountM d
  let c ← muxW az p.c a
  let few ← az &&w notTwo
  let n ← muxW few one two
  pure ⟨n, b, c, d⟩

/-- `FlowAdd`. -/
def flowM (fa fv a v zero : W .u64) : SemM (W .u64 × W .u64) := do
  let az ← a === zero
  let vz ← v === zero
  let skip ← az ||w vz
  let f0 ← fa === zero
  let fe ← fa === a
  let ok₁ ← skip ||w f0
  let ok ← ok₁ ||w fe
  requireW ok
  let u ← muxW skip zero v
  smallM u
  let s ← fv +w u
  smallM s
  let fa' ← muxW skip fa a
  pure (fa', s)

/-- `1`: one lane a level; the siblings are hash records one after another. -/
def climbProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let idx ← carryInW 0
  let v : DW := dwAt 3
  let w : DW := dwAt 7
  let zero ← constW 0#64
  let one ← constW 1#64
  let more ← neZeroW n
  let r ← withGuard more (do
    let s ← readD p
    let odd ← bit0W idx
    let l ← muxD odd s v
    let r ← muxD odd v s
    let v' ← hashD l r
    let l' ← muxD odd s w
    let r' ← muxD odd w s
    let w' ← hashD l' r'
    let idx' ← shrW idx 1
    let p' ← addKW p 2#64
    let n' ← n -w one
    callNextW one p' n' (idx' :: (v'.wires ++ w'.wires)))
  let last ← ~w more
  let e ← withGuard last (do
    requireEqW idx zero
    let x ← allocD v
    let y ← allocD w
    consAllocW x.fromHashPtr y.fromHashPtr)
  muxW more r (⟨e.id⟩ : W .u64)

/-- `2`: one lane a bit of the message; carried are the message left, the key so far, the account's key, the nonce and the
siblings of the one-time key. -/
def sigProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let m : DW := dwAt 2
  let acc : DW := dwAt 6
  let vk : DW := dwAt 10
  let i ← carryInW 12
  let sib ← carryInW 13
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let more ← neZeroW n
  let r ← withGuard more (do
    let x ← readD p
    let q ← addKW p 2#64
    let y ← readD q
    let h ← hashD x ⟨zero, zero, zero, zero⟩
    let bit ← bit0W m.a
    let l ← muxD bit y h
    let r ← muxD bit h y
    let a₁ ← hashD acc l
    let a₂ ← hashD a₁ r
    let a₀ ← shrW m.a 1
    let a₃ ← shlW m.b 63
    let ma ← a₀ ||w a₃
    let b₀ ← shrW m.b 1
    let b₃ ← shlW m.c 63
    let mb ← b₀ ||w b₃
    let c₀ ← shrW m.c 1
    let c₃ ← shlW m.d 63
    let mc ← c₀ ||w c₃
    let md ← shrW m.d 1
    let p' ← addKW p 4#64
    let n' ← n -w one
    callNextW two p' n' ([ma, mb, mc, md] ++ a₂.wires ++ vk.wires ++ [i, sib]))
  let last ← ~w more
  let _ ← withGuard last (do
    let x ← climbM sib i (BitVec.ofNat 64 keyDepth) acc acc
    sameD x.1 vk)
  muxW more r zero

/-- `3`: the last root, and the digests. -/
def haltProg : SemM (W .u64) := do
  let c := cw
  let zero ← constW 0#64
  requireEqW c.op zero
  let z : DW := ⟨zero, zero, zero, zero⟩
  let a ← chainM z [c.acc, c.done, ⟨c.fees, c.inbox, zero, zero⟩]
  let r ← chainM z [a, c.reg, ⟨c.vault, c.slot, c.bond, zero⟩]
  let root ← allocD r
  let s12 ← consAllocW c.exits.d zero
  let s11 ← consAllocW c.exits.c s12.fromConsPtr
  let s10 ← consAllocW c.exits.b s11.fromConsPtr
  let s9 ← consAllocW c.exits.a s10.fromConsPtr
  let s8 ← consAllocW c.deposits.d s9.fromConsPtr
  let s7 ← consAllocW c.deposits.c s8.fromConsPtr
  let s6 ← consAllocW c.deposits.b s7.fromConsPtr
  let s5 ← consAllocW c.deposits.a s6.fromConsPtr
  let s4 ← consAllocW c.claims.d s5.fromConsPtr
  let s3 ← consAllocW c.claims.c s4.fromConsPtr
  let s2 ← consAllocW c.claims.b s3.fromConsPtr
  let s1 ← consAllocW c.claims.a s2.fromConsPtr
  let s0 ← consAllocW c.acts s1.fromConsPtr
  let ret ← consAllocW root.fromHashPtr s0.fromConsPtr
  pure ret.fromConsPtr

/-- `4`. -/
def tickProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  requireEqW c.op zero
  let slot ← c.slot +w one
  let ok ← neZeroW slot
  requireW ok
  let acts ← c.acts +w one
  jumpM p { c with slot, acts }

/-- A verifier key's account at `p`: six blocks. -/
def readVk (p : W .u64) : SemM (DW × DW × DW × DW × DW × DW) := do
  let k ← readD p
  let p₁ ← addKW p 2#64
  let vk ← readD p₁
  let p₂ ← addKW p 4#64
  let m ← readD p₂
  let p₃ ← addKW p 6#64
  let fl ← readD p₃
  let p₄ ← addKW p 8#64
  let cm ← readD p₄
  let p₅ ← addKW p 10#64
  let pt ← readD p₅
  pure (k, vk, m, fl, cm, pt)

/-- Require a verifier key's tag; whether it has a floor. -/
def tagM (t : W .u64) : SemM (W .mask) := do
  let a ← constW tagPlain
  let b ← constW tagFloor
  let x ← t === a
  let y ← t === b
  let ok ← x ||w y
  requireW ok
  pure y

/-- `5`: the record, then `(amount, siblings)`. -/
def depositProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireEqW c.op zero
  let (k, vk, m, fl, cm, pt) ← readVk p
  let p₆ ← addKW p 12#64
  let (n, sib) ← consReadW p₆.toConsPtr
  let _ ← tagM m.a
  amountM n
  let pt' ← portM pt n zero zero zero
  let head ← chainM z [k, vk, m, fl, cm]
  let old ← hashD head pt
  let new ← hashD head pt'
  let acc ← putM sib k old new c.acc
  let inbox ← c.inbox +w one
  let ok ← neZeroW inbox
  requireW ok
  let vault ← c.vault +w n
  amountM vault
  let d₁ ← hashD c.deposits k
  let deposits ← hashD d₁ ⟨one, n, zero, zero⟩
  let acts ← c.acts +w one
  let q ← addKW p 14#64
  jumpM q { c with acc, inbox, vault, deposits, acts }

/-- `6`: the transaction's digest and its salt. -/
def beginProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireEqW c.op zero
  let tx ← readD p
  let p₁ ← addKW p 2#64
  let salt ← readD p₁
  let nm ← hashD z salt
  let ev ← hashD z tx
  let q ← addKW p 4#64
  jumpM q { c with tx, nm, ev, fn := zero, fa := zero, fv := zero, op := one, wr := zero }

/-- `7`: the key; data and block before; data and block after; `(siblings, whether it was there)`. -/
def writeProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let three ← constW 3#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireEqW c.op one
  let k ← readD p
  let p₁ ← addKW p 2#64
  let x ← readD p₁
  let p₂ ← addKW p 4#64
  let m₀ ← readD p₂
  let p₃ ← addKW p 6#64
  let x' ← readD p₃
  let p₄ ← addKW p 8#64
  let m' ← readD p₄
  let p₅ ← addKW p 10#64
  let (sib, was) ← consReadW p₅.toConsPtr
  let there ← bit0W was
  let m ← muxD there m₀ z
  -- What was there is no key's account.
  let t1 ← m.a === one
  let t2 ← m.a === two
  let t3 ← m.a === three
  let gone ← ~w there
  let k₁ ← t1 ||w t2
  let k₂ ← k₁ ||w t3
  let k₃ ← k₂ ||w gone
  requireW k₃
  -- What is left is an account without tokens, one with, or a mint.
  let u1 ← m'.a === one
  let u2 ← m'.a === two
  let u3 ← m'.a === three
  let c0 ← m'.c === zero
  let d0 ← m'.d === zero
  let plain₁ ← u1 &&w c0
  let plain ← plain₁ &&w d0
  let tok₁ ← u2 ||w u3
  let cn ← neZeroW m'.c
  let tok ← tok₁ &&w cn
  let ok ← plain ||w tok
  requireW ok
  amountM m'.b
  amountM m'.d
  let dl ← m'.b -w m.b
  smallM dl
  let fn ← c.fn +w dl
  smallM fn
  let neg ← zero -w m.d
  let held ← muxW t3 neg m.d
  let out ← zero -w held
  let neg' ← zero -w m'.d
  let held' ← muxW u3 neg' m'.d
  let f₁ ← flowM c.fa c.fv m.c out zero
  let f₂ ← flowM f₁.1 f₁.2 m'.c held' zero
  let r₀ ← chainM z [k, x, m, z, z, z]
  let old ← muxD there r₀ z
  let new ← chainM z [k, x', m', z, z, z]
  let acc ← putM sib k old new c.acc
  let w ← chainM z [old, new]
  let six ← constW 6#64
  let ev ← chainM c.ev [⟨six, zero, zero, zero⟩, w]
  let nm ← hashD c.nm k
  let ca ← chainM z [k, ⟨two, m'.c, zero, zero⟩]
  let cl ← withGuard u3 (hashD c.claims ca)
  let claims ← muxD u3 cl c.claims
  let q ← addKW p 12#64
  jumpM q { c with acc, nm, ev, claims, fn, fa := f₂.1, fv := f₂.2, wr := one }

/-- `8`: the record; the commitment after; `(lamports, asset)`, `(amount, how)`, `(siblings, signature)`, `(siblings of the
one-time key, _)`. -/
def legProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let ok ← neZeroW c.op
  requireW ok
  let (k, vk, m, fl, cm, pt) ← readVk p
  let p₆ ← addKW p 12#64
  let cm' ← readD p₆
  let p₇ ← addKW p 14#64
  let (d0, a) ← consReadW p₇.toConsPtr
  let p₈ ← addKW p 15#64
  let (d1, how) ← consReadW p₈.toConsPtr
  let p₉ ← addKW p 16#64
  let (sib, sig) ← consReadW p₉.toConsPtr
  let p₁₀ ← addKW p 17#64
  let (ksib, _) ← consReadW p₁₀.toConsPtr
  let _ ← tagM m.a
  let nonce ← m.b +w one
  let ok ← neZeroW nonce
  requireW ok
  let pt' ← portM pt d0 a d1 zero
  let fn ← c.fn +w d0
  smallM fn
  let f ← flowM c.fa c.fv a d1 zero
  let head ← chainM z [k, vk]
  let old ← chainM head [m, fl, cm, pt]
  let new ← chainM head [⟨m.a, nonce, m.c, m.d⟩, fl, cm', pt']
  let acc ← putM sib k old new c.acc
  let call ← chainM z [c.tx, k, cm', ⟨d0, a, d1, zero⟩]
  let l ← chainM call [cm, vk, c.inst, ⟨one, m.b, c.slot, zero⟩]
  let seven ← constW 7#64
  let ev ← chainM c.ev [⟨seven, zero, zero, zero⟩, call]
  let nm ← hashD c.nm k
  let signed ← bit0W how
  let bits ← constW 256#64
  let _ ← withGuard signed (callW two sig bits (l.wires ++ z.wires ++ vk.wires ++ [m.b, ksib]))
  let not ← ~w signed
  let cl ← withGuard not (hashD c.claims l)
  let claims ← muxD signed c.claims cl
  let q ← addKW p 18#64
  jumpM q { c with acc, nm, ev, claims, fn, fa := f.1, fv := f.2, op := two }

/-- `9`: the recipient, then `(amount, _)`. -/
def exitProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let two ← constW 2#64
  let ok ← neZeroW c.op
  requireW ok
  let to ← readD p
  let p₁ ← addKW p 2#64
  let (n, _) ← consReadW p₁.toConsPtr
  amountM n
  let fn ← c.fn +w n
  smallM fn
  let vault ← c.vault -w n
  amountM vault
  let eight ← constW 8#64
  let ev ← chainM c.ev [⟨eight, n, zero, zero⟩, ⟨zero, zero, zero, zero⟩]
  let e₁ ← hashD c.exits to
  let exits ← hashD e₁ ⟨two, n, zero, zero⟩
  let q ← addKW p 4#64
  jumpM q { c with vault, fn, ev, exits }

/-- `10`: `(fee, siblings of the transaction)`. -/
def finishProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let ok ← neZeroW c.op
  requireW ok
  let legs ← c.op === two
  let wrote ← c.wr === one
  let ok ← legs ||w wrote
  requireW ok
  let (fee, sib) ← consReadW p.toConsPtr
  amountM fee
  let s ← c.fn +w fee
  requireEqW s zero
  requireEqW c.fv zero
  let fees ← c.fees +w fee
  amountM fees
  sameD c.nm c.tx
  let done ← putM sib c.tx z c.tx c.done
  let nine ← constW 9#64
  let e ← hashD c.ev ⟨nine, fee, c.slot, zero⟩
  let cl ← withGuard wrote (hashD c.claims e)
  let claims ← muxD wrote cl c.claims
  let acts ← c.acts +w one
  let q ← addKW p 2#64
  jumpM q { c with done, fees, claims, acts, op := zero }

/-- `11`: the record; the next key; `(siblings of the account, of the next key in the registry)`, `(of the change, _)`. -/
def upgradeProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireEqW c.op zero
  let (k, vk, m, fl, cm, pt) ← readVk p
  let p₆ ← addKW p 12#64
  let vk' ← readD p₆
  let p₇ ← addKW p 14#64
  let (sib, rsib) ← consReadW p₇.toConsPtr
  let p₈ ← addKW p 15#64
  let (dsib, _) ← consReadW p₈.toConsPtr
  let floored ← tagM m.a
  let nonce ← m.b +w one
  let ok ← neZeroW nonce
  requireW ok
  let o₁ ← vk'.a ||w vk'.b
  let o₂ ← vk'.c ||w vk'.d
  let o₃ ← o₁ ||w o₂
  let ok ← neZeroW o₃
  requireW ok
  let _ ← putM rsib vk' vk' vk' c.reg
  let old ← chainM z [k, vk, m, fl, cm, pt]
  let new ← chainM z [k, vk', ⟨m.a, nonce, m.c, m.d⟩, fl, cm, pt]
  let acc ← putM sib k old new c.acc
  let three ← constW 3#64
  let four ← constW 4#64
  let five ← constW 5#64
  let u ← chainM z [k, vk', ⟨three, m.b, zero, zero⟩]
  let done ← putM dsib u z u c.done
  let h ← chainM z [vk, u, ⟨four, zero, zero, zero⟩]
  let f ← chainM z [fl, vk', ⟨five, zero, zero, zero⟩]
  let c₁ ← hashD c.claims h
  let c₂ ← withGuard floored (hashD c₁ f)
  let claims ← muxD floored c₂ c₁
  let acts ← c.acts +w one
  let q ← addKW p 16#64
  jumpM q { c with acc, done, claims, acts }

/-- `0`: opens `pre_root` (carried `0..3`) on the header at cells `0..8` and runs the tape. Carried `4..7` name the
instance. Cells: the three roots, `(vault, fees)`, `(inbox, slot)`, `(bond, tape)`. -/
def entryProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let inst : DW := dwAt 6
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let acc ← readD zero
  let p₁ ← constW 2#64
  let done ← readD p₁
  let p₂ ← constW 4#64
  let reg ← readD p₂
  let p₃ ← constW 6#64
  let (vault, fees) ← consReadW p₃.toConsPtr
  let p₄ ← constW 7#64
  let (inbox, slot) ← consReadW p₄.toConsPtr
  let p₅ ← constW 8#64
  let (bond, tape) ← consReadW p₅.toConsPtr
  let a ← chainM z [acc, done, ⟨fees, inbox, zero, zero⟩]
  let r ← chainM z [a, reg, ⟨vault, slot, bond, zero⟩]
  sameD r pre
  jumpM tape
    { acc, done, reg, inst, tx := z, nm := z, ev := z, claims := z, deposits := z, exits := z, vault, fees, inbox, slot, bond
      fn := zero, fa := zero, fv := zero, op := zero, wr := zero, acts := zero }

/-! ## The book -/

def entrySrc : SemSrc := SemM.regionC 0 "ssq_entry" 1 8 entryProg
def climbSrc : SemSrc := SemM.regionC 1 "ssq_climb" 1 9 climbProg
def sigSrc : SemSrc := SemM.regionC 2 "ssq_sig" 1 14 sigProg
def haltSrc : SemSrc := SemM.regionC 3 "ssq_halt" 1 ncarry haltProg
def tickSrc : SemSrc := SemM.regionC 4 "ssq_tick" 1 ncarry tickProg
def depositSrc : SemSrc := SemM.regionC 5 "ssq_deposit" 1 ncarry depositProg
def beginSrc : SemSrc := SemM.regionC 6 "ssq_begin" 1 ncarry beginProg
def writeSrc : SemSrc := SemM.regionC 7 "ssq_write" 1 ncarry writeProg
def legSrc : SemSrc := SemM.regionC 8 "ssq_leg" 1 ncarry legProg
def exitSrc : SemSrc := SemM.regionC 9 "ssq_exit" 1 ncarry exitProg
def finishSrc : SemSrc := SemM.regionC 10 "ssq_end" 1 ncarry finishProg
def upgradeSrc : SemSrc := SemM.regionC 11 "ssq_upgrade" 1 ncarry upgradeProg

/-- **The SolanaSquared step book.** -/
def solanaSquaredStepBook : SemBook where
  name := "solana_squared_step_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [entrySrc, climbSrc, sigSrc, haltSrc, tickSrc, depositSrc, beginSrc, writeSrc, legSrc, exitSrc, finishSrc, upgradeSrc]

/-- Four public argument words, the instance; thirteen public outputs, `Ac.words`. -/
def stepAbi : StateAbi := ⟨4, 13⟩

/-- What the entry proves: a header opens `pre`, and a run from it ends in the returned root and digests. -/
def Entry (mem : Heap) (pre inst : Dg) (ret : Word) : Prop :=
  ∃ (k : Nat) (c : Cx), c.op = 0#64 ∧ c.inst = inst ∧ ChainIn H Q Dg.zero (accBlocks c) ∧ ChainIn H Q Dg.zero (topBlocks H c) ∧
    chain H (topBlocks H c) = pre ∧ Item H Q k mem c ⟨Dg.zero, Dg.zero, Dg.zero, 0#64⟩ ret

def stepContracts : BookContracts solanaSquaredStepBook
  | 0, mem, _, _, cs, ret => Entry H Q mem (dgAt cs 0) (dgAt cs 4) ret
  | 1, mem, _, n, cs, ret =>
      Climbs H Q (cs.getD 0 0#64).toNat n.toNat (dgAt cs 1) (dgAt cs 5) (recAt mem (mem ret).1) (recAt mem (mem ret).2)
  | 2, _, _, n, cs, _ => SigLeft H Q n.toNat (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (cs.getD 12 0#64).toNat
  | k + 3, mem, _, _, cs, ret => Item H Q (k + 3) mem (Cx.of cs) (Ac.of cs) ret

end PanZk.Zkvm.SolanaSquared.Book
