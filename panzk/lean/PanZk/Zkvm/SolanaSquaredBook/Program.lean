-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Wires

/-!
# The SolanaSquared step book

One run takes a state's four-word root (`rootOf`) to another by a tape of items the prover supplies: `tick`, `register` a
key or a mint, `create` a key's account, `upgrade` it, a deposit of L1's queue, and an execution as `begin`, any `write`s,
`leg`s and `exit`s, `end`. An item is one lane of its region; it
opens the records it changes against the tree's root, checks them, and calls the region of the next item with the new
roots and counters (`Cx`) and the running digests of what it leaves to others (`Ac`).

**What the book checks itself**: each opening and each new root; that what an execution moves in lamports and in one other
asset comes to nothing; that no balance goes below zero; that the transaction was not done; that it is the transaction of
the accounts it touches and pays the exits it names (`owed`); that a mint is registered and of its own asset, and none of
lamports; that nothing is at a new account's address but lamports; that the vault holds what leaves.

**What comes from above always has a place** (`Liveness.lean`): `deposit` adds lamports to a key's account, and `credit` to a Solana account or to
a new one. No address is ever in another's way (`Places`). An entry may be a **call**: a Solana
message whose signers signed it above. `call` takes one: its lamports go to the account that pays for the message, and the next thing
to end is that message's transaction, whose evidence says `posted` where another's has signatures. `bounce` gives one back instead, and claims that its message does not run (`stuckOf`). A batch
that takes a call in has done one or the other. Or it may be an **account** of a Solana program, with its data: `arrive` puts it at its address, or
`bounce` gives it back. An entry of **tokens** of a mint that is registered here is added to the balance of a key's account (`bring`), as an asset that no mint of the ledger can
have (`fromL1`), and a transaction may send as many out again (`send`). It goes back whole (`tokens`) where the mint is not registered, or where the address has no account with room for it: the
item shows which, so whoever makes the batch does not choose.

**What it leaves as claims**: a claim is a digest of a statement somebody else must check (`Meaning`, in `Sound`):
accepted evidence for writes, the present key's consent to a change of key, that a key refines a floor, and a leg whose proof
is not one the book reads. A leg and a change of key may instead carry a one-time signature under the account's key, which `sig` checks here
(`SigOk`): hash chains, four to a lane. **A run without claims asks nothing further of its verifier.**

The public outputs are the number of actions and the digests of the claims, of the entries taken in and of the exits.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-! ## One-time signatures

A key is the root of a tree of `2^keyDepth` one-time keys; the account's nonce says which one signs, by its remainder. By its quotient it says of which
**generation** the key is, and a one-time key is of one generation: what it is the digest of starts at that number (`genOf`). A change of key goes on to the first nonce of the next generation, so
an account never runs out of one-time keys, and none of them is good at two nonces (`Rotation`). A one-time key is the
digest of the ends of `sigChains` hash chains, each three steps long. The digest to sign is hashed with a number the signer
looks for, until the base-four digits of the result add up to `sigSum`. The signature shows one value of each chain: the one
as many steps from the chain's start as the chain's digit. A greater digit is nearer the end, so whoever has a signature can
walk on to the values of greater digits and to no others; digits that add up to the same and differ somewhere are smaller
somewhere (`Sound`, `sig_once`). -/

def keyDepth : Nat := 10

/-- The chains of a one-time key: a digit of two bits each, of four words. -/
def sigChains : Nat := 128

/-- What the digits of a signed message add up to. Of 128 digits drawn evenly, one message in about eight thousand has this sum,
and its signature is checked by `3 * 128 - 234 = 150` steps. -/
def sigSum : Nat := 234

/-- The value `k` steps along a chain from `x`. -/
def walk (H : Comp) : Nat → Dg → Dg
  | 0, x => x
  | k + 1, x => walk H k (H x Dg.zero)

/-- The blocks of those steps were asked. -/
def WalkIn (H : Comp) (Q : Asked) : Nat → Dg → Prop
  | 0, _ => True
  | k + 1, x => Q x Dg.zero ∧ WalkIn H Q k (H x Dg.zero)

/-- The ends of the chains that `xs` are values of, each at the place its digit of `m` says, the lowest digit first. -/
def ends (H : Comp) : List Dg → Nat → List Dg
  | [], _ => []
  | x :: l, m => walk H (3 - m % 4) x :: ends H l (m / 4)

def EndsIn (H : Comp) (Q : Asked) : List Dg → Nat → Prop
  | [], _ => True
  | x :: l, m => WalkIn H Q (3 - m % 4) x ∧ EndsIn H Q l (m / 4)

/-- The sum of the `n` lowest digits of `m`. -/
def digitSum : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => m % 4 + digitSum n (m / 4)

/-- A one-time signature: the number its signer found, and one value of each chain. -/
structure Sig where
  salt : Word
  shown : List Dg

instance : Inhabited Sig := ⟨⟨0#64, []⟩⟩

def saltOf (s : Word) : Dg := ⟨s, 0#64, 0#64, 0#64⟩

/-- The number whose digits a signature of `m` with the salt `s` opens. -/
def salted (H : Comp) (m : Dg) (s : Word) : Nat := (H m (saltOf s)).nat

/-- Where the digest of the one-time key for the nonce `i` starts: at the number of its generation. No other chain starts at a block whose first word is zero, but those
that start at zero. -/
def genOf (i : Nat) : Dg := ⟨0#64, BitVec.ofNat 64 (i / 2 ^ keyDepth), 0#64, 0#64⟩

/-- **What each one-time key of a generation is for.** The last signs where the account's lamports go when its ledger ends (`WindOut`), and nothing in the ledger. The last but one signs at
most a change of key. So whatever an account signed, a change of key is left to it, and after that its way out. -/
def legKeys : Nat := 2 ^ keyDepth - 2
def changeKeys : Nat := 2 ^ keyDepth - 1

/-- `s` and `path` sign `m` with the one-time key of `vk` for the nonce `i`. -/
def SigOk (H : Comp) (Q : Asked) (vk : Dg) (i : Nat) (m : Dg) (s : Sig) (path : List Dg) : Prop :=
  s.shown.length = sigChains ∧ path.length = keyDepth ∧ Q m (saltOf s.salt) ∧
    digitSum sigChains (salted H m s.salt) = sigSum ∧ EndsIn H Q s.shown (salted H m s.salt) ∧
    ChainIn H Q (genOf i) (ends H s.shown (salted H m s.salt)) ∧
    Path H Q path (i % 2 ^ keyDepth) (chainFrom H (genOf i) (ends H s.shown (salted H m s.salt))) vk

/-! ## Digests the book makes -/

/-- What a transaction asks of a key's account: the transaction, the account, the commitment after, what moves. -/
def callOf (tx key com : Dg) (d0 a d1 : Word) : List Dg := [tx, key, com, ⟨d0, a, d1, 0#64⟩]

/-- The statement of a leg, for the instance `inst`. -/
def legOf (tx key com : Dg) (d0 a d1 : Word) (before vk inst : Dg) (nonce slot : Word) : List Dg :=
  callOf tx key com d0 a d1 ++ [before, vk, inst, ⟨1#64, nonce, slot, 0#64⟩]

/-- A change of key; the digest it is done under. -/
def handoverOf (key vk : Dg) (nonce : Word) : List Dg := [key, vk, ⟨3#64, nonce, 0#64, 0#64⟩]
/-- The present key agrees to the change `u`. -/
def consentOf (old u : Dg) : List Dg := [old, u, ⟨4#64, 0#64, 0#64, 0#64⟩]
/-- What the holder of a key signs of the claim `y`, in the instance `inst`: a claim of consent names no instance. -/
def sealOf (y inst : Dg) : List Dg := [y, inst, ⟨12#64, 0#64, 0#64, 0#64⟩]
/-- What a one-time key signs of the change of the key `vk` of the account `key` to `next`. -/
def changeOf (H : Comp) (vk key next : Dg) (nonce : Word) (inst : Dg) : List Dg := sealOf (chain H (consentOf vk (chain H (handoverOf key next nonce)))) inst
/-- The first nonce of the next generation (`firstOfNext`). -/
def nextFirst (nonce : Word) : Word := (nonce >>> 10 + 1#64) <<< 10
def floorOf (floor vk : Dg) : List Dg := [floor, vk, ⟨5#64, 0#64, 0#64, 0#64⟩]
/-- In the state with the root `root`, the entry of `n` lamports for `k` that carries `s` does not stay: by its kind, a message that does not run or an account that
cannot be let in. -/
def stuckOf (root k s : Dg) (n kind : Word) : List Dg := [root, k, s, ⟨11#64, n, kind, 0#64⟩]
/-- What the address of a key's account is of: its key, its floor, its first commitment, and a number its maker chose. A deposit names an account by its
address alone, so no other account may be made there. -/
def homeOf (floored : Bool) (vk fl cm : Dg) (number : Word) : List Dg := [vk, fl, cm, ⟨if floored then tagFloor else tagPlain, number, 0#64, 0#64⟩]
def evEnd (fee slot : Word) : Dg := ⟨9#64, fee, slot, 0#64⟩

/-- The digest of an account of the System program without data: the first four words of
`digest50("solana-squared.account/v1", 0³², [0], [])`. -/
def emptyData : Dg := ⟨0x8d0d4daa0a22a69f#64, 0xd2225da9f93fa9ce#64, 0x2963a44310df515a#64, 0x6125b3c4f7c0e17f#64⟩

/-! ### What crosses

One shape goes both ways between a ledger and the one above it: an entry of the queue above, and an exit. -/

/-- `n` lamports for `to`, and what `data` is of, by `kind`. -/
structure Crossing where
  to : Dg
  n : Word
  kind : Word
  data : Dg
  deriving DecidableEq

/-- Lamports alone. -/
def kValue : Word := 0#64
/-- A call. Down: a message its signers above sent, which runs as the entry is taken, or goes back. Up: an instruction for a program above. -/
def kCall : Word := 1#64
/-- An account of a Solana program, with the digest of its owner and data. -/
def kAccount : Word := 2#64
/-- Up only: the entry of the queue numbered in `data`, back to whom it named. -/
def kBack : Word := 3#64
/-- Tokens of the layer above: the first byte of the kind. The second is the mint's decimals. Down, `data` is of who has them back and the mint; up, it is the mint. -/
def kToken : Word := 5#64

/-- What crosses is tokens, and no lamports. -/
def Crossing.token (x : Crossing) : Bool := x.kind &&& 0xff#64 == kToken

/-- The lamports that cross. -/
def Crossing.lamports (x : Crossing) : Nat := if x.token then 0 else x.n.toNat

theorem Crossing.token_iff {x : Crossing} : x.token = true ↔ x.kind &&& 0xff#64 = kToken := beq_iff_eq

theorem Crossing.lamports_of {x : Crossing} (h : x.kind &&& 0xff#64 ≠ kToken) : x.lamports = x.n.toNat := by
  unfold Crossing.lamports; rw [ite_eq_right fun t => h (token_iff.1 t)]

theorem Crossing.lamports_token {x : Crossing} (h : x.kind &&& 0xff#64 = kToken) : x.lamports = 0 := by
  unfold Crossing.lamports; rw [ite_eq_left (token_iff.2 h)]

/-- The data of an entry: who has it back, and the digest of what it carries, zero for lamports alone. -/
def carried (H : Comp) (back what : Dg) : Dg := H back what

/-- What a batch pays when it gives the entry number `i` of `n` lamports back. -/
def givenBack (back : Dg) (n i : Word) : Crossing := ⟨back, n, kBack, ⟨i, 0#64, 0#64, 0#64⟩⟩

def Crossing.blocks (tag : Word) (x : Crossing) : List Dg := [x.to, x.data, ⟨tag, x.n, x.kind, 0#64⟩]

/-- The first block of the evidence of a transaction that an entry of the queue ordered: nobody signed it here. -/
def posted : Dg := ⟨10#64, 0#64, 0#64, 0#64⟩

/-- **The exits a transaction still owes**, as one digest. A transaction's own digest is of its salt, this, and the accounts it
touches, so whoever signs a leg of it signs who is paid, how much and what for. -/
def owed (H : Comp) : List Crossing → Dg
  | [] => Dg.zero
  | x :: l => H x.to (H x.data (H ⟨8#64, x.n, x.kind, 0#64⟩ (owed H l)))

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

/-- **An update of an account at the nonce `b` may be for `n`**: that one, or a later one that the account's key has (`inKey`). -/
structure MayBe (b n : Word) : Prop where
  later : b.toNat ≤ n.toNat
  own : n.toNat / generation = b.toNat / generation

/-- The 32 bytes `SSQ exit to whoever settled this`, as the ledger has an address (`bridge_vault::SETTLER`). L1 pays an exit to it to whoever carried the batch's
settlement (`SettlerPay.settler_is_who_carried`). -/
def settlerName : Dg := ⟨0x7469786520515353#64, 0x656f6877206f7420#64, 0x7474657320726576#64, 0x736968742064656c#64⟩

#guard [settlerName.a, settlerName.b, settlerName.c, settlerName.d].flatMap (fun w => (List.range 8).map fun i => (w.toNat >>> (8 * i)) % 256) ==
  "SSQ exit to whoever settled this".toUTF8.toList.map (·.toNat)

/-- **The slot `u` that the statement of a leg names**, in a batch of the slot `now`. What is claimed names the ledger's own slot: a key that is a program may read the time there. A one-time
signature may name a later slot, the last that it is good in: whoever signs does not know which batch will take it, and a one-time key signs once. The account's nonce goes on with the leg, so
one signature is taken once, in whichever of those slots. -/
structure GoodIn (signed : Bool) (now u : Word) : Prop where
  still : now.toNat ≤ u.toNat
  claimed : signed = false → u = now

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
  /-- What the execution still has to pay (`owed`). -/
  pay : Dg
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
  /-- `1` once the execution has a write; `2` in a call that has none yet, and does not end without. -/
  wr : Word

/-- What one item leaves: claims, deposits taken in, exits. -/
structure Left where
  claims : List Dg := []
  deposits : List Crossing := []
  exits : List Crossing := []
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

/-- The set with the root `r` has nothing kept by `key`, and with the record `[key, y]` there its root is `r'`. -/
structure Enters (key y r r' : Dg) : Prop where
  hashed : ChainIn H Q Dg.zero [key, y]
  put : Put H Q (slotOf key) Dg.zero (chain H [key, y]) r r'

/-- The set with the root `r` has the record `[key, y]`. -/
structure IsIn (key y r : Dg) : Prop where
  hashed : ChainIn H Q Dg.zero [key, y]
  put : ∃ r', Put H Q (slotOf key) (chain H [key, y]) (chain H [key, y]) r r'

/-- `n` tokens of the entry `e`, whose asset is `a`, do not stay with `k`: the registry has another entry of the asset or none, or nobody at `k` has room for them. -/
def NoRoom (acc reg k e : Dg) (a n : Word) : Prop :=
  ∃ (y x m fl cm pt r r' : Dg) (known there : Bool), ChainIn H Q Dg.zero [l1Key a, y] ∧
    Put H Q (slotOf (l1Key a)) (if known then chain H [l1Key a, y] else Dg.zero) (chain H [l1Key a, y]) reg r ∧ ChainIn H Q Dg.zero [k, x, m, fl, cm, pt] ∧
    Put H Q (slotOf k) (if there then chain H [k, x, m, fl, cm, pt] else Dg.zero) (chain H [k, x, m, fl, cm, pt]) acc r' ∧
    ¬ (y = e ∧ known = true ∧ there = true ∧ (m.a = tagPlain ∨ m.a = tagFloor) ∧ roomW pt a n = true)

/-- The blocks of the root of `c`: the trees and counters, then the registry, then what L1 holds. -/
def accBlocks (c : Cx) : List Dg := [c.acc, c.done, ⟨c.fees, c.inbox, 0#64, 0#64⟩]
def topBlocks (c : Cx) : List Dg := [chain H (accBlocks c), c.reg, ⟨c.vault, c.slot, c.bond, 0#64⟩]

/-- One item, by its region. -/
inductive Step : Nat → Cx → Left → Cx → Prop where
  | tick (c : Cx) (idle : c.op = 0#64) (room : c.slot + 1#64 ≠ 0#64) :
      Step 4 c { acts := 1 } { c with slot := c.slot + 1#64 }
  | deposit (c : Cx) (k vk m fl cm pt pt' acc' data : Dg) (n : Word) (idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64)
      (tag : m.a = tagPlain ∨ m.a = tagFloor) (amount : n.toNat < lim) (paid : PortAdd pt n 0#64 0#64 pt')
      (held : (c.vault + n).toNat < lim)
      (old : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt]) (new : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt'])
      (put : Put H Q (slotOf k) (chain H [k, vk, m, fl, cm, pt]) (chain H [k, vk, m, fl, cm, pt']) c.acc acc') :
      Step 5 c { deposits := [⟨k, n, kValue, data⟩], acts := 1 } { c with acc := acc', inbox := c.inbox + 1#64, vault := c.vault + n }
  | begin (c : Cx) (tx s pay : Dg) (idle : c.op = 0#64) (hs : Q s pay) (hn : ChainIn H Q Dg.zero [H s pay]) (he : ChainIn H Q Dg.zero [tx]) :
      Step 6 c {} { c with tx, nm := chain H [H s pay], ev := chain H [tx], pay, fn := 0#64, fa := 0#64, fv := 0#64, op := 1#64, wr := 0#64 }
  | write (c : Cx) (k x m x' m' acc' : Dg) (there : Bool) (fn' fa₁ fv₁ fa' fv' : Word) (first : c.op = 1#64)
      (kind : there = true → m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64) (gone : there = false → m = Dg.zero) (ok : WriteOk m')
      (lamports : Small (m'.b - m.b) ∧ fn' = c.fn + (m'.b - m.b) ∧ Small fn')
      (out : FlowAdd c.fa c.fv m.c (0#64 - tokenOf m) fa₁ fv₁) (in_ : FlowAdd fa₁ fv₁ m'.c (tokenOf m') fa' fv')
      (old : ChainIn H Q Dg.zero (solRec k x m)) (new : ChainIn H Q Dg.zero (solRec k x' m'))
      (put : Put H Q (slotOf k) (if there then chain H (solRec k x m) else Dg.zero) (chain H (solRec k x' m')) c.acc acc')
      (hw : ChainIn H Q Dg.zero [if there then chain H (solRec k x m) else Dg.zero, chain H (solRec k x' m')])
      (ha : ChainIn H Q Dg.zero (assetOfL k)) (hn : Q c.nm k)
      (minted : m'.a = 3#64 → (m'.c = (mintOf H k).a ∧ fromL1 m'.c = false) ∧ IsIn H Q (idKey (mintOf H k).a) (mintOf H k) c.reg)
      (he : ChainIn H Q c.ev [⟨6#64, 0#64, 0#64, 0#64⟩,
        chain H [if there then chain H (solRec k x m) else Dg.zero, chain H (solRec k x' m')]]) :
      Step 7 c {}
        { c with acc := acc', nm := H c.nm k, fn := fn', fa := fa', fv := fv', wr := 1#64
                 ev := chainFrom H c.ev [⟨6#64, 0#64, 0#64, 0#64⟩,
                  chain H [if there then chain H (solRec k x m) else Dg.zero, chain H (solRec k x' m')]] }
  /-- An update of a key's account, for its nonce `n`: the one it has come to, or a later one of the same generation. The account goes on from `n`, so nothing that was signed for a nonce before it
  is ever taken. Its statement names the slot `u`: the ledger's, or under a one-time signature a later one, the last that the signature is good in (`GoodIn`). -/
  | leg (c : Cx) (k vk m fl cm pt cm' pt' acc' : Dg) (d0 a d1 fn' fa' fv' : Word) (signed : Bool) (opened : c.op ≠ 0#64)
      (n : Word) (turn : MayBe m.b n) (tag : m.a = tagPlain ∨ m.a = tagFloor) (room : n + 1#64 ≠ 0#64) (moved : PortAdd pt d0 a d1 pt')
      (lamports : fn' = c.fn + d0 ∧ Small fn') (flow : FlowAdd c.fa c.fv a d1 fa' fv')
      (old : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt])
      (new : ChainIn H Q Dg.zero [k, vk, ⟨m.a, n + 1#64, m.c, m.d⟩, fl, cm', pt'])
      (put : Put H Q (slotOf k) (chain H [k, vk, m, fl, cm, pt]) (chain H [k, vk, ⟨m.a, n + 1#64, m.c, m.d⟩, fl, cm', pt']) c.acc acc')
      (u : Word) (good : GoodIn signed c.slot u)
      (hl : ChainIn H Q Dg.zero (legOf c.tx k cm' d0 a d1 cm vk c.inst n u)) (hn : Q c.nm k)
      (he : ChainIn H Q c.ev [⟨7#64, 0#64, 0#64, 0#64⟩, chain H (callOf c.tx k cm' d0 a d1)])
      (sig : signed = true → n.toNat % 2 ^ keyDepth < legKeys ∧
        ∃ ps path, SigOk H Q vk n.toNat (chain H (legOf c.tx k cm' d0 a d1 cm vk c.inst n u)) ps path) :
      Step 8 c { claims := if signed then [] else [chain H (legOf c.tx k cm' d0 a d1 cm vk c.inst n c.slot)] }
        { c with acc := acc', nm := H c.nm k, fn := fn', fa := fa', fv := fv', op := 2#64
                 ev := chainFrom H c.ev [⟨7#64, 0#64, 0#64, 0#64⟩, chain H (callOf c.tx k cm' d0 a d1)] }
  /-- More than a payment only beside evidence, which says what the message asks for; and nothing else gives an entry back. It is paid in lamports, so it is never
  of the kind that is paid in tokens: `send` is for those. -/
  | exit (c : Cx) (x : Crossing) (rest : Dg) (opened : c.op ≠ 0#64) (amount : x.n.toNat < lim) (small : Small (c.fn + x.n))
      (held : (c.vault - x.n).toNat < lim) (told : x.kind = kValue ∨ c.wr = 1#64) (own : x.kind ≠ kBack) (plain : x.kind &&& 0xff#64 ≠ kToken)
      (hp : Q ⟨8#64, x.n, x.kind, 0#64⟩ rest ∧ Q x.data (H ⟨8#64, x.n, x.kind, 0#64⟩ rest) ∧
        Q x.to (H x.data (H ⟨8#64, x.n, x.kind, 0#64⟩ rest)))
      (owes : c.pay = H x.to (H x.data (H ⟨8#64, x.n, x.kind, 0#64⟩ rest)))
      (he : ChainIn H Q c.ev [⟨8#64, x.n, x.kind, 0#64⟩, x.to, x.data]) :
      Step 9 c { exits := [x] }
        { c with vault := c.vault - x.n, fn := c.fn + x.n, pay := rest
                 ev := chainFrom H c.ev [⟨8#64, x.n, x.kind, 0#64⟩, x.to, x.data] }
  | finish (c : Cx) (fee : Word) (done' : Dg) (opened : c.op ≠ 0#64) (some_ : c.op = 2#64 ∨ c.wr = 1#64) (ran : c.wr ≠ 2#64) (amount : fee.toNat < lim)
      (native : c.fn + fee = 0#64) (other : c.fv = 0#64) (fees : (c.fees + fee).toNat < lim) (named : c.nm = c.tx)
      (paid : c.pay = Dg.zero) (put : Enters H Q c.tx Dg.zero c.done done') (he : Q c.ev (evEnd fee c.slot)) :
      Step 10 c { claims := if c.wr = 1#64 then [H c.ev (evEnd fee c.slot)] else [], acts := 1 }
        { c with done := done', fees := c.fees + fee, op := 0#64 }
  /-- A change of key, for the nonce `n` as a leg is, on to the next generation of one-time keys. The present key signs it, or that it agrees is a claim. -/
  | upgrade (c : Cx) (k vk m fl cm pt vk' acc' done' : Dg) (signed : Bool) (idle : c.op = 0#64)
      (n : Word) (turn : MayBe m.b n) (tag : m.a = tagPlain ∨ m.a = tagFloor) (room : nextFirst n ≠ 0#64) (some_ : vk' ≠ Dg.zero)
      (known : IsIn H Q vk' Dg.zero c.reg)
      (old : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt])
      (new : ChainIn H Q Dg.zero [k, vk', ⟨m.a, nextFirst n, m.c, m.d⟩, fl, cm, pt])
      (put : Put H Q (slotOf k) (chain H [k, vk, m, fl, cm, pt]) (chain H [k, vk', ⟨m.a, nextFirst n, m.c, m.d⟩, fl, cm, pt]) c.acc acc')
      (hu : ChainIn H Q Dg.zero (handoverOf k vk' n)) (hc : ChainIn H Q Dg.zero (consentOf vk (chain H (handoverOf k vk' n))))
      (hf : ChainIn H Q Dg.zero (floorOf fl vk'))
      (putDone : Enters H Q (chain H (handoverOf k vk' n)) Dg.zero c.done done')
      (sig : signed = true → n.toNat % 2 ^ keyDepth < changeKeys ∧ ∃ ps path, SigOk H Q vk n.toNat (chain H (changeOf H vk k vk' n c.inst)) ps path) :
      Step 11 c { claims := (if signed then [] else [chain H (consentOf vk (chain H (handoverOf k vk' n)))]) ++
          (if m.a = tagFloor then [chain H (floorOf fl vk')] else []), acts := 1 }
        { c with acc := acc', done := done' }
  | credit (c : Cx) (k x m acc' data : Dg) (there : Bool) (n : Word) (idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64)
      (amount : n.toNat < lim) (kind : m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64) (fresh : there = false → x = emptyData ∧ m = ⟨1#64, 0#64, 0#64, 0#64⟩)
      (total : (m.b + n).toNat < lim) (held : (c.vault + n).toNat < lim)
      (old : ChainIn H Q Dg.zero (solRec k x m)) (new : ChainIn H Q Dg.zero (solRec k x ⟨m.a, m.b + n, m.c, m.d⟩))
      (put : Put H Q (slotOf k) (if there then chain H (solRec k x m) else Dg.zero) (chain H (solRec k x ⟨m.a, m.b + n, m.c, m.d⟩)) c.acc acc') :
      Step 12 c { deposits := [⟨k, n, kValue, data⟩], acts := 1 } { c with acc := acc', inbox := c.inbox + 1#64, vault := c.vault + n }
  /-- A call is taken: its lamports go to the account that pays for the message, and the message's transaction is open. No other item can
  come before that transaction's end, and it does not end without evidence of what the message did. -/
  | call (c : Cx) (k x m acc' back s tx pay : Dg) (there : Bool) (n : Word) (idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64)
      (amount : n.toNat < lim) (kind : m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64) (fresh : there = false → x = emptyData ∧ m = ⟨1#64, 0#64, 0#64, 0#64⟩)
      (total : (m.b + n).toNat < lim) (held : (c.vault + n).toNat < lim)
      (old : ChainIn H Q Dg.zero (solRec k x m)) (new : ChainIn H Q Dg.zero (solRec k x ⟨m.a, m.b + n, m.c, m.d⟩))
      (put : Put H Q (slotOf k) (if there then chain H (solRec k x m) else Dg.zero) (chain H (solRec k x ⟨m.a, m.b + n, m.c, m.d⟩)) c.acc acc')
      (hd : Q back s) (hs : Q s pay) (hn : ChainIn H Q Dg.zero [H s pay]) (he : ChainIn H Q Dg.zero [tx, posted]) :
      Step 16 c { deposits := [⟨k, n, kCall, carried H back s⟩], acts := 1 }
        { c with acc := acc', inbox := c.inbox + 1#64, vault := c.vault + n, tx, nm := chain H [H s pay], ev := chain H [tx, posted], pay
                 fn := 0#64, fa := 0#64, fv := 0#64, op := 1#64, wr := 2#64 }
  /-- A call that does not run goes back, and an account that cannot be let in, and nothing else happens. That it is so is a claim about the state the batch is in
  there: who makes the batch cannot give back one that stays. -/
  | bounce (c : Cx) (k back s : Dg) (n kind : Word) (more : kind = kCall ∨ kind = kAccount) (idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64) (amount : n.toNat < lim)
      (hd : Q back s) (h₁ : ChainIn H Q Dg.zero (accBlocks c)) (h₂ : ChainIn H Q Dg.zero (topBlocks H c))
      (hs : ChainIn H Q Dg.zero (stuckOf (chain H (topBlocks H c)) k s n kind)) :
      Step 17 c { claims := [chain H (stuckOf (chain H (topBlocks H c)) k s n kind)], deposits := [⟨k, n, kind, carried H back s⟩]
                  exits := [givenBack back n c.inbox], acts := 1 }
        { c with inbox := c.inbox + 1#64 }
  /-- An account of a Solana program comes down to its address, where nothing is or lamports alone. The data the ledger has of it is the
  entry's. -/
  | arrive (c : Cx) (k acc' back what : Dg) (l n : Word) (there : Bool) (idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64) (amount : n.toNat < lim)
      (fresh : there = false → l = 0#64) (total : (l + n).toNat < lim) (held : (c.vault + n).toNat < lim)
      (old : ChainIn H Q Dg.zero (solRec k emptyData ⟨1#64, l, 0#64, 0#64⟩)) (new : ChainIn H Q Dg.zero (solRec k what ⟨1#64, l + n, 0#64, 0#64⟩))
      (put : Put H Q (slotOf k) (if there then chain H (solRec k emptyData ⟨1#64, l, 0#64, 0#64⟩) else Dg.zero)
        (chain H (solRec k what ⟨1#64, l + n, 0#64, 0#64⟩)) c.acc acc') (hd : Q back what) :
      Step 13 c { deposits := [⟨k, n, kAccount, carried H back what⟩], acts := 1 }
        { c with acc := acc', inbox := c.inbox + 1#64, vault := c.vault + n }
  /-- An entry of tokens goes back whole, where it cannot stay. `kind` is `kToken` with the mint's decimals in its second byte, and `mint` the mint's address. -/
  | tokens (c : Cx) (k back mint : Dg) (n kind : Word) (token : kind &&& 0xff#64 = kToken) (low : kind.toNat < 2 ^ 16) (idle : c.op = 0#64)
      (room : c.inbox + 1#64 ≠ 0#64) (hd : Q back mint) (hb : ChainIn H Q Dg.zero (bridgeOfL mint kind))
      (why : NoRoom H Q c.acc c.reg k (bridgeOf H mint kind) (mintAsset H kind mint) n) :
      Step 18 c { deposits := [⟨k, n, kind, carried H back mint⟩], exits := [⟨back, n, kind, mint⟩], acts := 1 }
        { c with inbox := c.inbox + 1#64 }
  /-- An entry of tokens of a registered mint is added to the balance of a key's account, which has lamports, or had, and no other asset. -/
  | bring (c : Cx) (k vk m fl cm pt pt' acc' back mint : Dg) (n kind : Word) (token : kind &&& 0xff#64 = kToken) (low : kind.toNat < 2 ^ 16) (idle : c.op = 0#64)
      (room : c.inbox + 1#64 ≠ 0#64) (tag : m.a = tagPlain ∨ m.a = tagFloor) (amount : n.toNat < lim) (used : pt.a ≠ 0#64)
      (paid : PortAdd pt 0#64 (mintAsset H kind mint) n pt') (hb : ChainIn H Q Dg.zero (bridgeOfL mint kind))
      (known : IsIn H Q (l1Key (mintAsset H kind mint)) (bridgeOf H mint kind) c.reg)
      (old : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt]) (new : ChainIn H Q Dg.zero [k, vk, m, fl, cm, pt'])
      (put : Put H Q (slotOf k) (chain H [k, vk, m, fl, cm, pt]) (chain H [k, vk, m, fl, cm, pt']) c.acc acc') (hd : Q back mint) :
      Step 19 c { deposits := [⟨k, n, kind, carried H back mint⟩], acts := 1 } { c with acc := acc', inbox := c.inbox + 1#64 }
  /-- Tokens of a registered mint leave with a transaction, whose accounts gave up as many (`flow`). The vault's lamports are as they were. -/
  | send (c : Cx) (x : Crossing) (rest : Dg) (fa' fv' : Word) (opened : c.op ≠ 0#64) (amount : x.n.toNat < lim) (token : x.kind &&& 0xff#64 = kToken)
      (low : x.kind.toNat < 2 ^ 16) (flow : FlowAdd c.fa c.fv (mintAsset H x.kind x.data) x.n fa' fv') (hb : ChainIn H Q Dg.zero (bridgeOfL x.data x.kind))
      (known : IsIn H Q (l1Key (mintAsset H x.kind x.data)) (bridgeOf H x.data x.kind) c.reg)
      (hp : Q ⟨8#64, x.n, x.kind, 0#64⟩ rest ∧ Q x.data (H ⟨8#64, x.n, x.kind, 0#64⟩ rest) ∧
        Q x.to (H x.data (H ⟨8#64, x.n, x.kind, 0#64⟩ rest)))
      (owes : c.pay = H x.to (H x.data (H ⟨8#64, x.n, x.kind, 0#64⟩ rest)))
      (he : ChainIn H Q c.ev [⟨20#64, x.n, x.kind, mintAsset H x.kind x.data⟩, x.to, x.data]) :
      Step 20 c { exits := [x] }
        { c with fa := fa', fv := fv', pay := rest, ev := chainFrom H c.ev [⟨20#64, x.n, x.kind, mintAsset H x.kind x.data⟩, x.to, x.data] }
  /-- An account of a key, at the address of what it is made of (`homeOf`). `l` lamports are there already, or nothing is. -/
  | create (c : Cx) (k vk fl cm acc' : Dg) (floored there : Bool) (number l : Word) (idle : c.op = 0#64) (some_ : vk ≠ Dg.zero)
      (plain : floored = false → fl = Dg.zero) (known : IsIn H Q vk Dg.zero c.reg)
      (home : ChainIn H Q Dg.zero (homeOf floored vk fl cm number)) (at_ : k = chain H (homeOf floored vk fl cm number))
      (old : ChainIn H Q Dg.zero (solRec k emptyData ⟨1#64, l, 0#64, 0#64⟩))
      (new : ChainIn H Q Dg.zero [k, vk, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm, if there then ⟨1#64, l, 0#64, 0#64⟩ else Dg.zero])
      (put : Put H Q (slotOf k) (if there then chain H (solRec k emptyData ⟨1#64, l, 0#64, 0#64⟩) else Dg.zero)
        (chain H [k, vk, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm, if there then ⟨1#64, l, 0#64, 0#64⟩ else Dg.zero]) c.acc acc')
      (hf : ChainIn H Q Dg.zero (floorOf fl vk)) :
      Step 14 c { claims := if floored then [chain H (floorOf fl vk)] else [], acts := 1 } { c with acc := acc' }
  | register (c : Cx) (vk reg' : Dg) (idle : c.op = 0#64) (some_ : vk.a ≠ 0#64) (put : Enters H Q vk Dg.zero c.reg reg') :
      Step 15 c { acts := 1 } { c with reg := reg' }
  /-- A mint is registered by its address, so whoever wants the id of another's asset has to find an address with it. -/
  | mint (c : Cx) (k reg' : Dg) (idle : c.op = 0#64) (some_ : (mintOf H k).a ≠ 0#64) (hashed : ChainIn H Q Dg.zero (assetOfL k))
      (put : Enters H Q (idKey (mintOf H k).a) (mintOf H k) c.reg reg') :
      Step 15 c { acts := 1 } { c with reg := reg' }
  /-- A mint of the layer above, with its decimals, so that its tokens have a balance here. Whoever is first with an id has it. -/
  | bridge (c : Cx) (mint reg' : Dg) (kind : Word) (idle : c.op = 0#64) (token : kind &&& 0xff#64 = kToken) (low : kind.toNat < 2 ^ 16)
      (hashed : ChainIn H Q Dg.zero (bridgeOfL mint kind)) (put : Enters H Q (l1Key (mintAsset H kind mint)) (bridgeOf H mint kind) c.reg reg') :
      Step 15 c { acts := 1 } { c with reg := reg' }

  /-- `n` lamports of the fees leave for whoever settles the batch. No other address can be named, so nobody signs it. -/
  | draw (c : Cx) (n : Word) (idle : c.op = 0#64) (amount : n.toNat < lim) (has : (c.fees - n).toNat < lim) (held : (c.vault - n).toNat < lim) :
      Step 21 c { exits := [⟨settlerName, n, kValue, Dg.zero⟩], acts := 1 } { c with fees := c.fees - n, vault := c.vault - n }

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

def inBlocks (l : List Crossing) : List Dg := l.flatMap (Crossing.blocks 1#64)
def outBlocks (l : List Crossing) : List Dg := l.flatMap (Crossing.blocks 2#64)

/-- The digests after `x`. -/
def Ac.after (a : Ac) (x : Left) : Ac :=
  ⟨chainFrom H a.claims x.claims, chainFrom H a.deposits (inBlocks x.deposits), chainFrom H a.exits (outBlocks x.exits),
    a.acts + w64 x.acts⟩

structure Ac.In (a : Ac) (x : Left) : Prop where
  claims : ChainIn H Q a.claims x.claims
  deposits : ChainIn H Q a.deposits (inBlocks x.deposits)
  exits : ChainIn H Q a.exits (outBlocks x.exits)

def Ac.words (a : Ac) : List Word := a.acts :: (a.claims.words ++ (a.deposits.words ++ a.exits.words))

/-- Count the non-halt rows of the step tape, independently of the output accumulator.
The row id of a `Run` is not a size bound. -/
inductive Tape (H : Comp) (Q : Asked) : Nat → Nat → Cx → Left → Dg → Prop where
  | halt (c : Cx) (idle : c.op = 0#64) (h₁ : ChainIn H Q Dg.zero (accBlocks c)) (h₂ : ChainIn H Q Dg.zero (topBlocks H c)) :
      Tape H Q 0 3 c {} (chain H (topBlocks H c))
  | more {rows k k' : Nat} {c c' : Cx} {x y : Left} {r : Dg} (step : Step H Q k c x c') (rest : Tape H Q rows k' c' y r) :
      Tape H Q (rows + 1) k c (x.add y) r

/-- With a fuel budget, retain the counted tape. Without one, recover the original relational contract. -/
def RunAt (budget : Option Nat) (k : Nat) (c : Cx) (x : Left) (r : Dg) : Prop :=
  match budget with
  | none => Run H Q k c x r
  | some n => ∃ rows ≤ n, Tape H Q rows k c x r

theorem RunAt.halt {H : Comp} {Q : Asked} {budget : Option Nat} (c : Cx) (idle : c.op = 0#64) (h₁ : ChainIn H Q Dg.zero (accBlocks c))
    (h₂ : ChainIn H Q Dg.zero (topBlocks H c)) : RunAt H Q budget 3 c {} (chain H (topBlocks H c)) := by
  cases budget with
  | none => exact Run.halt c idle h₁ h₂
  | some n => exact ⟨0, Nat.zero_le _, .halt c idle h₁ h₂⟩

theorem RunAt.more {H : Comp} {Q : Asked} {budget : Option Nat} {k k' : Nat} {c c' : Cx} {x y : Left} {r : Dg}
    (step : Step H Q k c x c') (rest : RunAt H Q budget k' c' y r) :
    RunAt H Q (budget.map Nat.succ) k c (x.add y) r := by
  cases budget with
  | none => exact Run.more step rest
  | some n =>
    obtain ⟨rows, bound, tape⟩ := rest
    exact ⟨rows + 1, Nat.succ_le_succ bound, .more step tape⟩

/-- The contract of an item's region. -/
def ItemAt (budget : Option Nat) (k : Nat) (mem : Heap) (c : Cx) (a : Ac) (ret : Word) : Prop :=
  ∃ (x : Left) (r : Dg), RunAt H Q budget k c x r ∧ a.In H Q x ∧ recAt mem (mem ret).1 = r ∧
    (List.range 13).map (spineWord mem (mem ret).2) = (a.after H x).words

abbrev Item := ItemAt H Q none

theorem ItemAt.next {budget : Option Nat} {k k' : Nat} {mem : Heap} {c c' : Cx} {a a' : Ac} {x : Left} {ret : Word} (step : Step H Q k c x c')
    (ha : a.In H Q x) (e : a' = a.after H x) (h : ItemAt H Q budget k' mem c' a' ret) : ItemAt H Q (budget.map Nat.succ) k mem c a ret := by
  obtain ⟨y, r, run, hin, hr, hw⟩ := h
  subst e
  refine ⟨x.add y, r, .more step run, ⟨ChainIn.append.2 ⟨ha.claims, hin.claims⟩, ?_, ?_⟩, hr, ?_⟩
  · simp only [Left.add, inBlocks, List.flatMap_append]; exact ChainIn.append.2 ⟨ha.deposits, hin.deposits⟩
  · simp only [Left.add, outBlocks, List.flatMap_append]; exact ChainIn.append.2 ⟨ha.exits, hin.exits⟩
  · rw [hw]
    simp only [Ac.after, Left.add, inBlocks, outBlocks, List.flatMap_append, chainFrom_append, w64, BitVec.ofNat_add, BitVec.add_assoc]

/-! ## Carried words -/

def dgAt (cs : List Word) (i : Nat) : Dg := ⟨cs.getD i 0#64, cs.getD (i + 1) 0#64, cs.getD (i + 2) 0#64, cs.getD (i + 3) 0#64⟩

def ncarry : Nat := 55

def Cx.of (cs : List Word) : Cx where
  acc := dgAt cs 0
  done := dgAt cs 4
  reg := dgAt cs 8
  inst := dgAt cs 12
  tx := dgAt cs 16
  nm := dgAt cs 20
  ev := dgAt cs 24
  pay := dgAt cs 40
  vault := cs.getD 44 0#64
  fees := cs.getD 45 0#64
  inbox := cs.getD 46 0#64
  slot := cs.getD 47 0#64
  bond := cs.getD 48 0#64
  fn := cs.getD 49 0#64
  fa := cs.getD 50 0#64
  fv := cs.getD 51 0#64
  op := cs.getD 52 0#64
  wr := cs.getD 53 0#64

def Ac.of (cs : List Word) : Ac := ⟨dgAt cs 28, dgAt cs 32, dgAt cs 36, cs.getD 54 0#64⟩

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
  pay : DW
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
    c.deposits.wires ++ c.exits.wires ++ c.pay.wires ++
    [c.vault, c.fees, c.inbox, c.slot, c.bond, c.fn, c.fa, c.fv, c.op, c.wr, c.acts]

def CW.cx (V : Nat → Word) (c : CW) : Cx where
  acc := c.acc.v V
  done := c.done.v V
  reg := c.reg.v V
  inst := c.inst.v V
  tx := c.tx.v V
  nm := c.nm.v V
  ev := c.ev.v V
  pay := c.pay.v V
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
  pay := dwAt 42
  vault := ⟨46⟩
  fees := ⟨47⟩
  inbox := ⟨48⟩
  slot := ⟨49⟩
  bond := ⟨50⟩
  fn := ⟨51⟩
  fa := ⟨52⟩
  fv := ⟨53⟩
  op := ⟨54⟩
  wr := ⟨55⟩
  acts := ⟨56⟩

/-- The digests before a step of the tree and after it, under the same siblings. -/
def Climbs (idx : Nat) (n : Nat) (v w r r' : Dg) : Prop :=
  ∃ sibs : List Dg, sibs.length = n ∧ Path H Q sibs idx v r ∧ Path H Q sibs idx w r'

/-- `n` lanes of a signature left, four chains each, on the digits of `m` from `acc` with the digits before them adding up to `sum`:
the values open to the one-time key `key`. A signature has a lane or more. -/
def SigLeft (n : Nat) (m acc : Dg) (sum : Word) (key : Dg) : Prop :=
  n ≠ 0 → ∃ xs : List Dg, xs.length = 4 * n ∧ EndsIn H Q xs m.nat ∧ ChainIn H Q acc (ends H xs m.nat) ∧
    chainFrom H acc (ends H xs m.nat) = key ∧ sum + w64 (digitSum (4 * n) m.nat) = w64 sigSum

/-- `n` levels over the leaf `x` at `idx`, all other leaves being `e`: the root. -/
def Lone (idx n : Nat) (x e r : Dg) : Prop :=
  idx < 2 ^ n ∧ r = treeRoot H n (set (fun _ => e) idx x) ∧ TreeIn H Q n (set (fun _ => e) idx x)

/-- Under the digit `q` of its place, the key numbered `i` has `v` in the tree `T`, and with `w` there instead it is `T'`. -/
def Under32 (i : Nat) (v w : Dg) (q : Nat) (T T' : Dg) : Prop :=
  ∃ (u u' : Dg) (sibs : List Dg), sibs.length = 32 ∧ Path H Q sibs (digit q (placeOf H i)) u T ∧ Path H Q sibs (digit q (placeOf H i)) u' T' ∧ Rises H Q i v w (q + 1) u u'

/-- `x` is what is left of the place of the key numbered `i` after its first `q` digits. -/
def LeftOf (x : Dg) (q i : Nat) : Prop := x.nat = placeOf H i / 2 ^ (32 * q)

/-! ## The programs -/

/-- How many regions are items: those from `3` on. -/
def items : Nat := 19
def rTree : Nat := 22
def rNest : Nat := 23
def rLone : Nat := 24

/-- Addresses shared by the three place regions and their callers.
Use the same words for the program's calls and the source indices. -/
structure PlaceIds where
  climb : Word
  tree : Word
  nest : Word
  lone : Word

def stepPlaceIds : PlaceIds := ⟨1#64, w64 rTree, w64 rNest, w64 rLone⟩

/-- Call the region of the next item, whose tag is the first word of cell `p`; its own cells follow. -/
def jumpM (p : W .u64) (c : CW) : SemM (W .u64) := do
  let t ← consReadW p.toConsPtr
  let three ← constW 3#64
  let k ← t.1 -w three
  let all ← constW (BitVec.ofNat 64 items)
  requireLtW k all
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

/-- The two digests at `p`, two records. -/
def rootsM (p : W .u64) : SemM (DW × DW) := do
  let r ← consReadW p.toConsPtr
  let x ← readD r.1
  let y ← readD r.2
  pure (x, y)

/-- The key whose place is `at_` has `v` in the map with root `r`: the root with `w` there. What shows it is at `sib`. -/
def placeMAt (tree : Word) (sib : W .u64) (at_ v w r : DW) : SemM DW := do
  let t ← constW tree
  let q ← constW 0#64
  let p ← callW t sib q (at_.wires ++ (v.wires ++ w.wires))
  let x ← rootsM p
  sameD x.1 r
  pure x.2

def placeM := placeMAt stepPlaceIds.tree

/-- The same, of the key itself. -/
def putM (sib : W .u64) (key v w r : DW) : SemM DW := do
  let zero ← constW 0#64
  let at_ ← hashD ⟨zero, zero, zero, zero⟩ key
  placeM sib at_ v w r

/-- `Enters`: the new root. -/
def enterM (sib : W .u64) (key y r : DW) : SemM DW := do
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let at_ ← hashD z key
  let x ← hashD at_ y
  placeM sib at_ z x r

/-- `IsIn`. -/
def memberM (sib : W .u64) (key y r : DW) : SemM Unit := do
  let zero ← constW 0#64
  let at_ ← hashD ⟨zero, zero, zero, zero⟩ key
  let x ← hashD at_ y
  let _ ← placeM sib at_ x x r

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

/-- A digest as a number, 32 bits to the right. -/
def shiftD (x : DW) : SemM DW := do
  let a₀ ← shrW x.a 32
  let a₁ ← shlW x.b 32
  let a ← a₀ ||w a₁
  let b₀ ← shrW x.b 32
  let b₁ ← shlW x.c 32
  let b ← b₀ ||w b₁
  let c₀ ← shrW x.c 32
  let c₁ ← shlW x.d 32
  let c ← c₀ ||w c₁
  let d ← shrW x.d 32
  pure ⟨a, b, c, d⟩

/-- The digit `q` of the place `x`, `q` below eight. -/
def digitM (x : DW) (q : W .u64) : SemM (W .u64) := do
  let b₀ ← bit0W q
  let q₁ ← shrW q 1
  let b₁ ← bit0W q₁
  let q₂ ← shrW q 2
  let b₂ ← bit0W q₂
  let l ← muxW b₁ x.b x.a
  let h ← muxW b₁ x.d x.c
  let w ← muxW b₂ h l
  let r ← shrW w 32
  let y ← muxW b₀ r w
  let t ← shlW y 32
  shrW t 32

/-- One tree of the 32 levels over a digit. Carried: what is left of the key's place, and what the key has and gets; `arg1` is the digit's number. At `p`: `(siblings, whether
the leaf is more than the key's own)`, `_`; what shows that follows. Returns the roots before and after. -/
def treeProgAt (ids : PlaceIds) : SemM (W .u64) := do
  let p ← arg0W
  let q ← arg1W
  let at_ : DW := dwAt 2
  let v : DW := dwAt 6
  let w : DW := dwAt 10
  let (sib, how) ← consReadW p.toConsPtr
  let more ← bit0W how
  let below ← withGuard more (do
    let p' ← addKW p 2#64
    let nest ← constW ids.nest
    let o ← callW nest p' q (at_.wires ++ (v.wires ++ w.wires))
    rootsM o)
  let u ← muxD more below.1 v
  let u' ← muxD more below.2 w
  let hi ← shlW at_.a 32
  let idx ← shrW hi 32
  let climb ← constW ids.climb
  let levels ← constW 32#64
  callW climb sib levels (idx :: (u.wires ++ u'.wires))

/-- A leaf that is more than the key's own: the tree of several, or another key's record, for which the two get a tree. Carried as in `treeProgAt`. At `p`: `(what shows the tree
of the next digit, how)`; then the other key and the five blocks of its record, or one. The lowest bit of `how` says whether it is another's record, and the next whether that has six blocks. -/
def nestProgAt (ids : PlaceIds) : SemM (W .u64) := do
  let p ← arg0W
  let q ← arg1W
  let at_ : DW := dwAt 2
  let v : DW := dwAt 6
  let w : DW := dwAt 10
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let (next, how) ← consReadW p.toConsPtr
  let one ← constW 1#64
  let q' ← q +w one
  let seven ← constW 7#64
  requireLtW q seven
  let left ← shiftD at_
  let tree ← constW ids.tree
  let o ← callW tree next q' (left.wires ++ (v.wires ++ w.wires))
  let T ← rootsM o
  let down ← hashD z T.1
  let new ← hashD z T.2
  let split ← bit0W how
  let how' ← shrW how 1
  let long ← bit0W how'
  let p₁ ← addKW p 2#64
  let j ← readD p₁
  let p₂ ← addKW p 4#64
  let b ← readD p₂
  let place ← hashD z j
  let short ← hashD place b
  let p₃ ← addKW p 6#64
  let b₂ ← readD p₃
  let p₄ ← addKW p 8#64
  let b₃ ← readD p₄
  let p₅ ← addKW p 10#64
  let b₄ ← readD p₅
  let p₆ ← addKW p 12#64
  let b₅ ← readD p₆
  let six ← chainM short [b₂, b₃, b₄, b₅]
  let x ← muxD long six short
  let idx ← digitM place q'
  withGuard split (do
    sameD v z
    let lone ← constW ids.lone
    let levels ← constW 32#64
    let o ← callW lone zero levels (idx :: (x.wires ++ z.wires))
    let t ← readD o
    sameD t T.1)
  let u ← muxD split x down
  let a ← allocD u
  let c ← allocD new
  let ret ← consAllocW a.fromHashPtr c.fromHashPtr
  pure ret.fromConsPtr

/-- One lane a level of a tree with one leaf `x` at `idx`, all others being `e` (`Lone`). -/
def loneProgAt (ids : PlaceIds) : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let idx ← carryInW 0
  let x : DW := dwAt 3
  let e : DW := dwAt 7
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW ids.lone
  let more ← neZeroW n
  let r ← withGuard more (do
    let odd ← bit0W idx
    let l ← muxD odd e x
    let r ← muxD odd x e
    let x' ← hashD l r
    let e' ← hashD e e
    let idx' ← shrW idx 1
    let n' ← n -w one
    callNextW self p n' (idx' :: (x'.wires ++ e'.wires)))
  let last ← ~w more
  let o ← withGuard last (do
    requireEqW idx zero
    allocD x)
  muxW more r (⟨o.id⟩ : W .u64)

def treeProg := treeProgAt stepPlaceIds
def nestProg := nestProgAt stepPlaceIds
def loneProg := loneProgAt stepPlaceIds

/-- A chain's value at `p`, walked to the chain's end from the place the two bits of `w` at `off` say, and hashed into `acc`; `sum`
with those bits added. An even digit is one step from the next odd one, and a digit below two is two steps from the one two above. -/
def linkM (zero : W .u64) (w : W .u64) (off : UInt8) (p : W .u64) (acc : DW) (sum : W .u64) : SemM (DW × W .u64) := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let x ← readD p
  let s ← shrW w off
  let three ← constW 3#64
  let d ← s &&w three
  let sum' ← sum +w d
  let odd ← bit0W s
  let even ← ~w odd
  let h₁ ← withGuard even (hashD x z)
  let v₁ ← muxD odd x h₁
  let two ← constW 2#64
  let low ← d <w two
  let h₃ ← withGuard low (do
    let h₂ ← hashD v₁ z
    hashD h₂ z)
  let v₃ ← muxD low h₃ v₁
  let a ← hashD acc v₃
  pure (a, sum')

/-- `2`: one lane a byte of the message, four chains; carried are the message left, the one-time key so far and the sum of the digits
so far. The lane of the last byte checks the sum and returns the one-time key, which the caller looks for under the account's key. -/
def sigProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let m : DW := dwAt 2
  let acc : DW := dwAt 6
  let sum ← carryInW 8
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let l₀ ← linkM zero m.a 0 p acc sum
  let p₁ ← addKW p 2#64
  let l₁ ← linkM zero m.a 2 p₁ l₀.1 l₀.2
  let p₂ ← addKW p 4#64
  let l₂ ← linkM zero m.a 4 p₂ l₁.1 l₁.2
  let p₃ ← addKW p 6#64
  let l₃ ← linkM zero m.a 6 p₃ l₂.1 l₂.2
  let a₀ ← shrW m.a 8
  let a₃ ← shlW m.b 56
  let ma ← a₀ ||w a₃
  let b₀ ← shrW m.b 8
  let b₃ ← shlW m.c 56
  let mb ← b₀ ||w b₃
  let c₀ ← shrW m.c 8
  let c₃ ← shlW m.d 56
  let mc ← c₀ ||w c₃
  let md ← shrW m.d 8
  let p' ← addKW p 8#64
  let n' ← n -w one
  let more ← neZeroW n'
  let r ← withGuard more (callNextW two p' n' ([ma, mb, mc, md] ++ l₃.1.wires ++ [l₃.2]))
  let last ← ~w more
  let e ← withGuard last (do
    let t ← constW (BitVec.ofNat 64 sigSum)
    requireEqW l₃.2 t
    allocD l₃.1)
  muxW more r (⟨e.id⟩ : W .u64)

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

/-- What every entry does beside its account: the queue's count, the digest of the entries taken in, the number of actions. -/
def takeM (c : CW) (k data : DW) (n kind zero one : W .u64) : SemM (W .u64 × DW × W .u64) := do
  let inbox ← c.inbox +w one
  let ok ← neZeroW inbox
  requireW ok
  let deposits ← chainM c.deposits [k, data, ⟨one, n, kind, zero⟩]
  let acts ← c.acts +w one
  pure (inbox, deposits, acts)

/-- The same of an entry of lamports. -/
def queueM (c : CW) (k data : DW) (n kind zero one : W .u64) : SemM (W .u64 × DW × W .u64) := do
  amountM n
  takeM c k data n kind zero one

/-- `5`: the record, then `(amount, siblings)`, `_`, the entry's data. -/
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
  let vault ← c.vault +w n
  amountM vault
  let p₇ ← addKW p 14#64
  let data ← readD p₇
  let (inbox, deposits, acts) ← queueM c k data n zero zero one
  let q ← addKW p 16#64
  jumpM q { c with acc, inbox, vault, deposits, acts }

/-- `6`: the transaction's digest, its salt, what it owes. -/
def beginProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireEqW c.op zero
  let tx ← readD p
  let p₁ ← addKW p 2#64
  let s ← readD p₁
  let p₂ ← addKW p 4#64
  let pay ← readD p₂
  let salt ← hashD s pay
  let nm ← hashD z salt
  let ev ← hashD z tx
  let q ← addKW p 6#64
  jumpM q { c with tx, nm, ev, pay, fn := zero, fa := zero, fv := zero, op := one, wr := zero }

/-- The tag `t` is a Solana account's or a mint's, or `else_`. -/
def solM (t one two three : W .u64) (else_ : W .mask) : SemM Unit := do
  let t1 ← t === one
  let t2 ← t === two
  let t3 ← t === three
  let k₁ ← t1 ||w t2
  let k₂ ← k₁ ||w t3
  let k₃ ← k₂ ||w else_
  requireW k₃

/-- `WriteOk`; whether the block is a mint's. -/
def leaveM (m : DW) (zero one two three : W .u64) : SemM (W .mask) := do
  let u1 ← m.a === one
  let u2 ← m.a === two
  let u3 ← m.a === three
  let c0 ← m.c === zero
  let d0 ← m.d === zero
  let plain₁ ← u1 &&w c0
  let plain ← plain₁ &&w d0
  let tok₁ ← u2 ||w u3
  let cn ← neZeroW m.c
  let tok ← tok₁ &&w cn
  let ok ← plain ||w tok
  requireW ok
  amountM m.b
  amountM m.d
  pure u3

/-- `tokenOf`. -/
def tokenM (m : DW) (zero three : W .u64) : SemM (W .u64) := do
  let u ← m.a === three
  let neg ← zero -w m.d
  muxW u neg m.d

/-- A mint at `k` is of the asset of its entry `e`, which is registered, and which is none of the layer above. -/
def mintedM (mint : W .mask) (rsib a zero : W .u64) (e reg : DW) : SemM Unit :=
  withGuard mint (do
    requireEqW a e.a
    let h ← shrW a 48
    let l ← constW l1Class
    let is ← h === l
    let own ← ~w is
    requireW own
    memberM rsib ⟨zero, e.a, zero, zero⟩ e reg)

/-- `kind` is of tokens. -/
def tokenKindM (kind : W .u64) : SemM Unit := do
  let byte ← constW 0xff#64
  let low ← kind &&w byte
  let five ← constW 5#64
  requireEqW low five
  let top ← constW 0x10000#64
  requireLtW kind top

/-- The entry of a mint of the layer above and its asset (`bridgeOf`, `mintAsset`). -/
def bridgeM (mint : DW) (kind zero : W .u64) : SemM (DW × W .u64) := do
  let tag ← constW 19#64
  let e ← chainM ⟨zero, zero, zero, zero⟩ [mint, ⟨tag, kind, zero, zero⟩]
  let bits ← constW 0xffffffffffff#64
  let l ← e.a &&w bits
  let l1 ← constW 0x351D000000000000#64
  let a ← l ||w l1
  pure (e, a)

/-- Whether two digests are one. -/
def eqDM (x y : DW) : SemM (W .mask) := do
  let e₁ ← x.a === y.a
  let e₂ ← x.b === y.b
  let e₃ ← x.c === y.c
  let e₄ ← x.d === y.d
  let e₅ ← e₁ &&w e₂
  let e₆ ← e₅ &&w e₃
  e₆ &&w e₄

/-- `roomW`. -/
def roomM (pt : DW) (a n : W .u64) : SemM (W .mask) := do
  let one ← constW 1#64
  let two ← constW 2#64
  let k ← constW 0x4000000000000000#64
  let r₁ ← pt.a === one
  let r₂ ← pt.a === two
  let r₃ ← pt.c === a
  let r₄ ← r₂ &&w r₃
  let r₅ ← r₁ ||w r₄
  let s₁ ← n <w k
  let d ← pt.d +w n
  let s₂ ← d <w k
  let s ← s₁ &&w s₂
  r₅ &&w s

/-- `7`: the key; data and block before; data and block after; `(siblings, whether it was there)`, `(siblings of the mint in
the registry, _)`. -/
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
  let p₆ ← addKW p 11#64
  let (rsib, _) ← consReadW p₆.toConsPtr
  let there ← bit0W was
  let m ← muxD there m₀ z
  -- What was there is no key's account.
  let gone ← ~w there
  solM m.a one two three gone
  let mint ← leaveM m' zero one two three
  let dl ← m'.b -w m.b
  smallM dl
  let fn ← c.fn +w dl
  smallM fn
  let held ← tokenM m zero three
  let out ← zero -w held
  let held' ← tokenM m' zero three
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
  let e ← chainM z [k, ⟨two, zero, zero, zero⟩]
  let _ ← mintedM mint rsib m'.c zero e c.reg
  let q ← addKW p 12#64
  jumpM q { c with acc, nm, ev, fn, fa := f₂.1, fv := f₂.2, wr := one }

/-- A signature at `sig`, with the salt `salt`, of the digest `l` by the one-time key of `vk` for the nonce `nonce`, whose siblings are at `ksib`: one of the first `most` of its
generation. -/
def signedM (l vk : DW) (nonce salt sig ksib zero : W .u64) (most : Nat) : SemM Unit := do
  let two ← constW 2#64
  let lanes ← constW 32#64
  let low ← constW 1023#64
  let place ← nonce &&w low
  let top ← constW (BitVec.ofNat 64 most)
  requireLtW place top
  let gen ← shrW nonce 10
  let start : DW := ⟨zero, gen, zero, zero⟩
  let msg ← hashD l ⟨salt, zero, zero, zero⟩
  let o ← callW two sig lanes (msg.wires ++ start.wires ++ [zero])
  let key ← readD o
  let x ← climbM ksib place (BitVec.ofNat 64 keyDepth) key key
  sameD x.1 vk

/-- What a key signs of the claim `y`. -/
def sealM (z y inst : DW) (zero : W .u64) : SemM DW := do
  let c ← constW 12#64
  chainM z [y, inst, ⟨c, zero, zero, zero⟩]

/-- The nonces `b` and `n` are of one generation. -/
def ownM (b n : W .u64) : SemM Unit := do
  let x ← shrW n 10
  let y ← shrW b 10
  requireEqW x y

/-- `8`: the record; the commitment after; `(lamports, asset)`, `(amount, how)`, `(siblings, signature)`, `(siblings of the
one-time key, the signature's salt)`. The lowest bit of `how` says whether it is signed, the ten above it how many of the account's nonces it leaves out, and the rest how many slots after the
ledger's the slot is that a signature names (`GoodIn`): none where the leg is claimed. -/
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
  let (ksib, salt) ← consReadW p₁₀.toConsPtr
  let _ ← tagM m.a
  let signed ← bit0W how
  let rest ← shrW how 1
  let low ← constW 1023#64
  let left ← rest &&w low
  let n ← m.b +w left
  let nonce ← n +w one
  requireLtW m.b nonce
  ownM m.b n
  let far ← shrW how 11
  let kept ← muxW signed far zero
  requireEqW far kept
  let last ← c.slot +w far
  requireLeW c.slot last
  let pt' ← portM pt d0 a d1 zero
  let fn ← c.fn +w d0
  smallM fn
  let f ← flowM c.fa c.fv a d1 zero
  let head ← chainM z [k, vk]
  let old ← chainM head [m, fl, cm, pt]
  let new ← chainM head [⟨m.a, nonce, m.c, m.d⟩, fl, cm', pt']
  let acc ← putM sib k old new c.acc
  let call ← chainM z [c.tx, k, cm', ⟨d0, a, d1, zero⟩]
  let l ← chainM call [cm, vk, c.inst, ⟨one, n, last, zero⟩]
  let seven ← constW 7#64
  let ev ← chainM c.ev [⟨seven, zero, zero, zero⟩, call]
  let nm ← hashD c.nm k
  let _ ← withGuard signed (signedM l vk n salt sig ksib zero legKeys)
  let not ← ~w signed
  let cl ← withGuard not (hashD c.claims l)
  let claims ← muxD signed c.claims cl
  let q ← addKW p 18#64
  jumpM q { c with acc, nm, ev, claims, fn, fa := f.1, fv := f.2, op := two }

/-- `9`: the recipient, what the transaction owes after this exit, the exit's data, then `(amount, kind)`. -/
def exitProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let three ← constW 3#64
  let ok ← neZeroW c.op
  requireW ok
  let to ← readD p
  let p₁ ← addKW p 2#64
  let pay ← readD p₁
  let p₂ ← addKW p 4#64
  let data ← readD p₂
  let p₃ ← addKW p 6#64
  let (n, kind) ← consReadW p₃.toConsPtr
  amountM n
  let value ← kind === zero
  let wrote ← c.wr === one
  let told ← value ||w wrote
  requireW told
  let back ← kind === three
  let own ← ~w back
  requireW own
  let byte ← constW 0xff#64
  let low ← kind &&w byte
  let five ← constW 5#64
  let token ← low === five
  let plain ← ~w token
  requireW plain
  let fn ← c.fn +w n
  smallM fn
  let vault ← c.vault -w n
  amountM vault
  let eight ← constW 8#64
  let o₁ ← hashD ⟨eight, n, kind, zero⟩ pay
  let o₂ ← hashD data o₁
  let o₃ ← hashD to o₂
  sameD c.pay o₃
  let ev ← chainM c.ev [⟨eight, n, kind, zero⟩, to, data]
  let exits ← chainM c.exits [to, data, ⟨two, n, kind, zero⟩]
  let q ← addKW p 8#64
  jumpM q { c with vault, fn, ev, exits, pay }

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
  let owes ← c.wr === two
  let ran ← ~w owes
  requireW ran
  let (fee, sib) ← consReadW p.toConsPtr
  amountM fee
  let s ← c.fn +w fee
  requireEqW s zero
  requireEqW c.fv zero
  let fees ← c.fees +w fee
  amountM fees
  sameD c.nm c.tx
  sameD c.pay z
  let done ← enterM sib c.tx z c.done
  let nine ← constW 9#64
  let e ← hashD c.ev ⟨nine, fee, c.slot, zero⟩
  let cl ← withGuard wrote (hashD c.claims e)
  let claims ← muxD wrote cl c.claims
  let acts ← c.acts +w one
  let q ← addKW p 2#64
  jumpM q { c with done, fees, claims, acts, op := zero }

/-- The nonce that an update is for, of an account at the nonce `b`: as many after it as `how` says above its lowest bit, in the same generation. There is a nonce after it. -/
def laterM (b how one : W .u64) : SemM (W .u64) := do
  let left ← shrW how 1
  let n ← b +w left
  let after ← n +w one
  requireLtW b after
  ownM b n
  pure n

/-- The first nonce of the next generation (`nextFirst`), where there is one. -/
def nextNonceM (n one : W .u64) : SemM (W .u64) := do
  let gen ← shrW n 10
  let gen' ← gen +w one
  let nonce ← shlW gen' 10
  let ok ← neZeroW nonce
  requireW ok
  pure nonce

/-- The claims after a change of key whose claim is `h`: those there were, where the key `vk` signed it for the nonce `n`, and one more where it did not. -/
def agreeM (z h vk inst claims : DW) (how n salt sig ksib zero : W .u64) : SemM DW := do
  let signed ← bit0W how
  let _ ← withGuard signed (do
    let s ← sealM z h inst zero
    signedM s vk n salt sig ksib zero changeKeys)
  let not ← ~w signed
  let cl ← withGuard not (hashD claims h)
  muxD signed claims cl

/-- What lies past the record of a change of key: the next key, and seven words. -/
def changeReadM (p : W .u64) : SemM (DW × (W .u64 × W .u64) × (W .u64 × W .u64) × (W .u64 × W .u64) × W .u64) := do
  let p₆ ← addKW p 12#64
  let vk' ← readD p₆
  let p₇ ← addKW p 14#64
  let a ← consReadW p₇.toConsPtr
  let p₈ ← addKW p 15#64
  let b ← consReadW p₈.toConsPtr
  let p₉ ← addKW p 16#64
  let c ← consReadW p₉.toConsPtr
  let p₁₀ ← addKW p 17#64
  let d ← consReadW p₁₀.toConsPtr
  pure (vk', a, b, c, d.1)

/-- `11`: the record; the next key; `(siblings of the account, of the next key in the registry)`, `(of the change, how)`, `(signature, siblings of the one-time key)`, `(the
signature's salt, _)`. `how` is as in a leg. -/
def upgradeProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireEqW c.op zero
  let (k, vk, m, fl, cm, pt) ← readVk p
  let (vk', (sib, rsib), (dsib, how), (sig, ksib), salt) ← changeReadM p
  let floored ← tagM m.a
  let n ← laterM m.b how one
  let nonce ← nextNonceM n one
  let ok ← neZeroW vk'.a
  requireW ok
  memberM rsib vk' z c.reg
  let old ← chainM z [k, vk, m, fl, cm, pt]
  let new ← chainM z [k, vk', ⟨m.a, nonce, m.c, m.d⟩, fl, cm, pt]
  let acc ← putM sib k old new c.acc
  let three ← constW 3#64
  let four ← constW 4#64
  let five ← constW 5#64
  let u ← chainM z [k, vk', ⟨three, n, zero, zero⟩]
  let done ← enterM dsib u z c.done
  let h ← chainM z [vk, u, ⟨four, zero, zero, zero⟩]
  let f ← chainM z [fl, vk', ⟨five, zero, zero, zero⟩]
  let c₁ ← agreeM z h vk c.inst c.claims how n salt sig ksib zero
  let c₂ ← withGuard floored (hashD c₁ f)
  let claims ← muxD floored c₂ c₁
  let acts ← c.acts +w one
  let q ← addKW p 18#64
  jumpM q { c with acc, done, claims, acts }

/-- Lamports for a Solana account: at `p` its key, data and block, `(amount, siblings)`, `(whether it is there, _)`. Where nothing is, the
account made is the System program's, without data. What comes back is the key, the amount, the new tree and the new vault. -/
def creditM (c : CW) (p zero one : W .u64) : SemM (DW × W .u64 × DW × W .u64) := do
  let two ← constW 2#64
  let three ← constW 3#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireEqW c.op zero
  let k ← readD p
  let p₁ ← addKW p 2#64
  let x₀ ← readD p₁
  let p₂ ← addKW p 4#64
  let m₀ ← readD p₂
  let p₃ ← addKW p 6#64
  let (n, sib) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 7#64
  let (was, _) ← consReadW p₄.toConsPtr
  let there ← bit0W was
  let ea ← constW emptyData.a
  let eb ← constW emptyData.b
  let ec ← constW emptyData.c
  let ed ← constW emptyData.d
  let x ← muxD there x₀ ⟨ea, eb, ec, ed⟩
  let m ← muxD there m₀ ⟨one, zero, zero, zero⟩
  let no ← neZeroW zero
  solM m.a one two three no
  let b ← m.b +w n
  amountM b
  let head ← chainM z [k, x]
  let r₀ ← chainM head [m, z, z, z]
  let old ← muxD there r₀ z
  let new ← chainM head [⟨m.a, b, m.c, m.d⟩, z, z, z]
  let acc ← putM sib k old new c.acc
  let vault ← c.vault +w n
  amountM vault
  pure (k, n, acc, vault)

/-- `12`: the account and the amount as `creditM` reads them; the entry's data. -/
def creditProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let (k, n, acc, vault) ← creditM c p zero one
  let p₅ ← addKW p 8#64
  let data ← readD p₅
  let (inbox, deposits, acts) ← queueM c k data n zero zero one
  let q ← addKW p 10#64
  jumpM q { c with acc, inbox, vault, deposits, acts }

/-- `16`: the account and the amount; who has the entry back; the message's salt; its transaction's digest; what that owes. -/
def callProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let (k, n, acc, vault) ← creditM c p zero one
  let p₅ ← addKW p 8#64
  let back ← readD p₅
  let p₆ ← addKW p 10#64
  let s ← readD p₆
  let data ← hashD back s
  let (inbox, deposits, acts) ← queueM c k data n one zero one
  let p₇ ← addKW p 12#64
  let tx ← readD p₇
  let p₈ ← addKW p 14#64
  let pay ← readD p₈
  let salt ← hashD s pay
  let nm ← hashD z salt
  let ten ← constW 10#64
  let ev ← chainM z [tx, ⟨ten, zero, zero, zero⟩]
  let two ← constW 2#64
  let q ← addKW p 16#64
  jumpM q { c with acc, inbox, vault, deposits, acts, tx, nm, ev, pay, fn := zero, fa := zero, fv := zero, op := one, wr := two }

/-- An entry goes back: at `p` who has it, and what it carried. `k` is whom it was for. What comes back is the queue's count, the digests of
the entries and of the exits, the number of actions, and what it carried. -/
def backM (c : CW) (p : W .u64) (k : DW) (n kind zero one : W .u64) : SemM (W .u64 × DW × DW × W .u64 × DW) := do
  let two ← constW 2#64
  let three ← constW 3#64
  let back ← readD p
  let p₁ ← addKW p 2#64
  let what ← readD p₁
  let data ← hashD back what
  let (inbox, deposits, acts) ← queueM c k data n kind zero one
  let exits ← chainM c.exits [back, ⟨c.inbox, zero, zero, zero⟩, ⟨two, n, three, zero⟩]
  pure (inbox, deposits, exits, acts, what)

/-- `17`: whom a call or an account was for; who has it back; what it carried; `(amount, kind)`. The claim names the root of the state it is in. -/
def bounceProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  requireEqW c.op zero
  let k ← readD p
  let p₁ ← addKW p 6#64
  let (n, kind) ← consReadW p₁.toConsPtr
  let two ← constW 2#64
  let call ← kind === one
  let account ← kind === two
  let more ← call ||w account
  requireW more
  let p₂ ← addKW p 2#64
  let (inbox, deposits, exits, acts, s) ← backM c p₂ k n kind zero one
  let z : DW := ⟨zero, zero, zero, zero⟩
  let a ← chainM z [c.acc, c.done, ⟨c.fees, c.inbox, zero, zero⟩]
  let r ← chainM z [a, c.reg, ⟨c.vault, c.slot, c.bond, zero⟩]
  let eleven ← constW 11#64
  let stuck ← chainM z [r, k, s, ⟨eleven, n, kind, zero⟩]
  let claims ← hashD c.claims stuck
  let q ← addKW p 8#64
  jumpM q { c with inbox, deposits, exits, claims, acts }

/-- `13`: the address; `(amount, siblings)`; `(whether an account is there, its lamports)`; who has the entry back; the account's digest. -/
def arriveProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireEqW c.op zero
  let k ← readD p
  let p₁ ← addKW p 2#64
  let (n, sib) ← consReadW p₁.toConsPtr
  let p₂ ← addKW p 3#64
  let (was, l₀) ← consReadW p₂.toConsPtr
  let there ← bit0W was
  let l ← muxW there l₀ zero
  let ea ← constW emptyData.a
  let eb ← constW emptyData.b
  let ec ← constW emptyData.c
  let ed ← constW emptyData.d
  let b ← l +w n
  amountM b
  let p₃ ← addKW p 4#64
  let back ← readD p₃
  let p₄ ← addKW p 6#64
  let what ← readD p₄
  let data ← hashD back what
  let r₀ ← chainM z [k, ⟨ea, eb, ec, ed⟩, ⟨one, l, zero, zero⟩, z, z, z]
  let old ← muxD there r₀ z
  let new ← chainM z [k, what, ⟨one, b, zero, zero⟩, z, z, z]
  let acc ← putM sib k old new c.acc
  let vault ← c.vault +w n
  amountM vault
  let (inbox, deposits, acts) ← queueM c k data n two zero one
  let q ← addKW p 8#64
  jumpM q { c with acc, inbox, vault, deposits, acts }

/-- `18`: the record at whom tokens were for; who has them back; the mint; `(amount, kind)`, `(siblings of that account, of the mint's entry in the registry)`; the entry that the registry has of the
asset; `(whether there is an account, whether there is an entry)`, two words of zero. Where there is no account the record is the address and what the program makes of nothing. -/
def tokensProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireEqW c.op zero
  let (k, x, m, fl, cm, pt) ← readVk p
  let p₁ ← addKW p 12#64
  let back ← readD p₁
  let p₂ ← addKW p 14#64
  let mint ← readD p₂
  let p₃ ← addKW p 16#64
  let (n, kind) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 17#64
  let (sib, rsib) ← consReadW p₄.toConsPtr
  let p₅ ← addKW p 18#64
  let y ← readD p₅
  let p₆ ← addKW p 20#64
  let (was, had) ← consReadW p₆.toConsPtr
  let there ← bit0W was
  let known ← bit0W had
  tokenKindM kind
  let (e, a) ← bridgeM mint kind zero
  let key : DW := ⟨zero, a, one, zero⟩
  let s ← chainM z [key, y]
  let s₀ ← muxD known s z
  let _ ← putM rsib key s₀ s c.reg
  let leaf ← chainM z [k, x, m, fl, cm, pt]
  let w ← muxD there leaf z
  let _ ← putM sib k w leaf c.acc
  let f₁ ← eqDM y e
  let plain ← constW tagPlain
  let floor ← constW tagFloor
  let t₁ ← m.a === plain
  let t₂ ← m.a === floor
  let f₂ ← t₁ ||w t₂
  let f₃ ← roomM pt a n
  let g₁ ← f₁ &&w known
  let g₂ ← g₁ &&w there
  let g₃ ← g₂ &&w f₂
  let g₄ ← g₃ &&w f₃
  let no ← ~w g₄
  requireW no
  let data ← hashD back mint
  let (inbox, deposits, acts) ← takeM c k data n kind zero one
  let exits ← chainM c.exits [back, mint, ⟨two, n, kind, zero⟩]
  let q ← addKW p 22#64
  jumpM q { c with inbox, deposits, exits, acts }

/-- `19`: the record; who has the tokens back; the mint; `(amount, kind)`, `(siblings of the account, of the mint's entry in the registry)`. -/
def bringProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireEqW c.op zero
  let (k, vk, m, fl, cm, pt) ← readVk p
  let p₁ ← addKW p 12#64
  let back ← readD p₁
  let p₂ ← addKW p 14#64
  let mint ← readD p₂
  let p₃ ← addKW p 16#64
  let (n, kind) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 17#64
  let (sib, rsib) ← consReadW p₄.toConsPtr
  tokenKindM kind
  let (e, a) ← bridgeM mint kind zero
  memberM rsib ⟨zero, a, one, zero⟩ e c.reg
  let _ ← tagM m.a
  amountM n
  let used ← neZeroW pt.a
  requireW used
  let pt' ← portM pt zero a n zero
  let head ← chainM z [k, vk, m, fl, cm]
  let old ← hashD head pt
  let new ← hashD head pt'
  let acc ← putM sib k old new c.acc
  let data ← hashD back mint
  let (inbox, deposits, acts) ← takeM c k data n kind zero one
  let q ← addKW p 18#64
  jumpM q { c with acc, inbox, deposits, acts }

/-- `20`: the recipient, what the transaction owes after this exit, the mint, then `(amount, kind)`, `(siblings of the mint's entry in the registry, _)`. -/
def sendProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let two ← constW 2#64
  let ok ← neZeroW c.op
  requireW ok
  let to ← readD p
  let p₁ ← addKW p 2#64
  let pay ← readD p₁
  let p₂ ← addKW p 4#64
  let mint ← readD p₂
  let p₃ ← addKW p 6#64
  let (n, kind) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 7#64
  let (rsib, _) ← consReadW p₄.toConsPtr
  amountM n
  tokenKindM kind
  let (e, a) ← bridgeM mint kind zero
  let one' ← constW 1#64
  memberM rsib ⟨zero, a, one', zero⟩ e c.reg
  let f ← flowM c.fa c.fv a n zero
  let eight ← constW 8#64
  let o₁ ← hashD ⟨eight, n, kind, zero⟩ pay
  let o₂ ← hashD mint o₁
  let o₃ ← hashD to o₂
  sameD c.pay o₃
  let twenty ← constW 20#64
  let ev ← chainM c.ev [⟨twenty, n, kind, a⟩, to, mint]
  let exits ← chainM c.exits [to, mint, ⟨two, n, kind, zero⟩]
  let q ← addKW p 8#64
  jumpM q { c with ev, exits, pay, fa := f.1, fv := f.2 }

/-- `14`: the key; its floor; its commitment; `(siblings of the place, of the key in the registry)`, `(whether it has a floor, its maker's number)`,
`(whether lamports are there, how many)`. The address is made here (`homeOf`). -/
def createProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireEqW c.op zero
  let vk ← readD p
  let p₁ ← addKW p 2#64
  let fl₀ ← readD p₁
  let p₂ ← addKW p 4#64
  let cm ← readD p₂
  let p₃ ← addKW p 6#64
  let (sib, rsib) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 7#64
  let (how, number) ← consReadW p₄.toConsPtr
  let p₅ ← addKW p 8#64
  let (was, l) ← consReadW p₅.toConsPtr
  let floored ← bit0W how
  let there ← bit0W was
  let fl ← muxD floored fl₀ z
  let a ← constW tagFloor
  let b ← constW tagPlain
  let tag ← muxW floored a b
  let ok ← neZeroW vk.a
  requireW ok
  memberM rsib vk z c.reg
  let k ← chainM z [vk, fl, cm, ⟨tag, number, zero, zero⟩]
  let ea ← constW emptyData.a
  let eb ← constW emptyData.b
  let ec ← constW emptyData.c
  let ed ← constW emptyData.d
  let r₀ ← chainM z [k, ⟨ea, eb, ec, ed⟩, ⟨one, l, zero, zero⟩, z, z, z]
  let old ← muxD there r₀ z
  let pt ← muxD there ⟨one, l, zero, zero⟩ z
  let new ← chainM z [k, vk, ⟨tag, zero, zero, zero⟩, fl, cm, pt]
  let acc ← putM sib k old new c.acc
  let five ← constW 5#64
  let f ← chainM z [fl, vk, ⟨five, zero, zero, zero⟩]
  let cl ← withGuard floored (hashD c.claims f)
  let claims ← muxD floored cl c.claims
  let acts ← c.acts +w one
  let q ← addKW p 10#64
  jumpM q { c with acc, claims, acts }

/-- `15`: a verifier key, or the address of a mint; `(siblings in the registry, how)`. The lowest bit of `how` says whether it is a mint of the ledger, the next whether it is one of the layer
above, and from the ninth on it has the kind of that one's tokens. The first word of a key is no zero, and so with the id of an asset, zero being lamports'. -/
def registerProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireEqW c.op zero
  let x ← readD p
  let p₁ ← addKW p 2#64
  let (sib, how) ← consReadW p₁.toConsPtr
  let mint ← bit0W how
  let how₁ ← shrW how 1
  let above ← bit0W how₁
  let kind ← shrW how 8
  withGuard above (tokenKindM kind)
  let two ← constW 2#64
  let m ← chainM z [x, ⟨two, zero, zero, zero⟩]
  let (e, a) ← bridgeM x kind zero
  let key₀ ← muxD above ⟨zero, a, one, zero⟩ x
  let y₀ ← muxD above e z
  let first₀ ← muxW above a x.a
  let key ← muxD mint ⟨zero, m.a, zero, zero⟩ key₀
  let y ← muxD mint m y₀
  let first ← muxW mint m.a first₀
  let ok ← neZeroW first
  requireW ok
  let reg ← enterM sib key y c.reg
  let acts ← c.acts +w one
  let q ← addKW p 4#64
  jumpM q { c with reg, acts }

/-- `21`: `(how many lamports, _)`. -/
def drawProg : SemM (W .u64) := do
  let p ← arg0W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireEqW c.op zero
  let (n, _) ← consReadW p.toConsPtr
  amountM n
  let fees ← c.fees -w n
  amountM fees
  let vault ← c.vault -w n
  amountM vault
  let sa ← constW settlerName.a
  let sb ← constW settlerName.b
  let sc ← constW settlerName.c
  let sd ← constW settlerName.d
  let exits ← chainM c.exits [⟨sa, sb, sc, sd⟩, z, ⟨two, n, zero, zero⟩]
  let acts ← c.acts +w one
  let q ← addKW p 2#64
  jumpM q { c with fees, vault, exits, acts }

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
    { acc, done, reg, inst, tx := z, nm := z, ev := z, claims := z, deposits := z, exits := z, pay := z, vault, fees, inbox, slot, bond
      fn := zero, fa := zero, fv := zero, op := zero, wr := zero, acts := zero }

/-! ## The book -/

def entrySrc : SemSrc := SemM.regionC 0 "ssq_entry" 1 8 entryProg
def climbSrc : SemSrc := SemM.regionC 1 "ssq_climb" 1 9 climbProg
def sigSrc : SemSrc := SemM.regionC 2 "ssq_sig" 1 9 sigProg
def haltSrc : SemSrc := SemM.regionC 3 "ssq_halt" 1 ncarry haltProg
def tickSrc : SemSrc := SemM.regionC 4 "ssq_tick" 1 ncarry tickProg
def depositSrc : SemSrc := SemM.regionC 5 "ssq_deposit" 1 ncarry depositProg
def beginSrc : SemSrc := SemM.regionC 6 "ssq_begin" 1 ncarry beginProg
def writeSrc : SemSrc := SemM.regionC 7 "ssq_write" 1 ncarry writeProg
def legSrc : SemSrc := SemM.regionC 8 "ssq_leg" 1 ncarry legProg
def exitSrc : SemSrc := SemM.regionC 9 "ssq_exit" 1 ncarry exitProg
def finishSrc : SemSrc := SemM.regionC 10 "ssq_end" 1 ncarry finishProg
def upgradeSrc : SemSrc := SemM.regionC 11 "ssq_upgrade" 1 ncarry upgradeProg
def creditSrc : SemSrc := SemM.regionC 12 "ssq_credit" 1 ncarry creditProg
def arriveSrc : SemSrc := SemM.regionC 13 "ssq_arrive" 1 ncarry arriveProg
def createSrc : SemSrc := SemM.regionC 14 "ssq_create" 1 ncarry createProg
def registerSrc : SemSrc := SemM.regionC 15 "ssq_register" 1 ncarry registerProg
def callSrc : SemSrc := SemM.regionC 16 "ssq_call" 1 ncarry callProg
def bounceSrc : SemSrc := SemM.regionC 17 "ssq_bounce" 1 ncarry bounceProg
def tokensSrc : SemSrc := SemM.regionC 18 "ssq_tokens" 1 ncarry tokensProg
def bringSrc : SemSrc := SemM.regionC 19 "ssq_bring" 1 ncarry bringProg
def sendSrc : SemSrc := SemM.regionC 20 "ssq_send" 1 ncarry sendProg
def drawSrc : SemSrc := SemM.regionC 21 "ssq_draw" 1 ncarry drawProg
def treeSrcAt (ids : PlaceIds) (name : String) : SemSrc := SemM.regionC ids.tree.toNat name 1 12 (treeProgAt ids)
def nestSrcAt (ids : PlaceIds) (name : String) : SemSrc := SemM.regionC ids.nest.toNat name 1 12 (nestProgAt ids)
def loneSrcAt (ids : PlaceIds) (name : String) : SemSrc := SemM.regionC ids.lone.toNat name 1 9 (loneProgAt ids)

def treeSrc : SemSrc := SemM.regionC rTree "ssq_tree" 1 12 treeProg
def nestSrc : SemSrc := SemM.regionC rNest "ssq_nest" 1 12 nestProg
def loneSrc : SemSrc := SemM.regionC rLone "ssq_lone" 1 9 loneProg

example : treeSrcAt stepPlaceIds "ssq_tree" = treeSrc := rfl
example : nestSrcAt stepPlaceIds "ssq_nest" = nestSrc := rfl
example : loneSrcAt stepPlaceIds "ssq_lone" = loneSrc := rfl

/-- **The SolanaSquared step book.** -/
def solanaSquaredStepBook : SemBook where
  name := "solana_squared_step_v8"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [entrySrc, climbSrc, sigSrc, haltSrc, tickSrc, depositSrc, beginSrc, writeSrc, legSrc, exitSrc, finishSrc, upgradeSrc,
    creditSrc, arriveSrc, createSrc, registerSrc, callSrc, bounceSrc, tokensSrc, bringSrc, sendSrc, drawSrc, treeSrc, nestSrc, loneSrc]

/-- Four public argument words, the instance; thirteen public outputs, `Ac.words`. -/
def stepAbi : StateAbi := ⟨4, 13⟩

/-- What the entry proves: a header opens `pre`, and a run from it ends in the returned root and digests. -/
def EntryAt (budget : Option Nat) (mem : Heap) (pre inst : Dg) (ret : Word) : Prop :=
  ∃ (k : Nat) (c : Cx), c.op = 0#64 ∧ c.inst = inst ∧ ChainIn H Q Dg.zero (accBlocks c) ∧ ChainIn H Q Dg.zero (topBlocks H c) ∧
    chain H (topBlocks H c) = pre ∧ ItemAt H Q budget k mem c ⟨Dg.zero, Dg.zero, Dg.zero, 0#64⟩ ret

abbrev Entry := EntryAt H Q none

def stepContractsAt (budget : Option Nat) : BookContracts solanaSquaredStepBook
  | 0, mem, _, _, cs, ret => EntryAt H Q budget mem (dgAt cs 0) (dgAt cs 4) ret
  | 1, mem, _, n, cs, ret =>
      Climbs H Q (cs.getD 0 0#64).toNat n.toNat (dgAt cs 1) (dgAt cs 5) (recAt mem (mem ret).1) (recAt mem (mem ret).2)
  | 2, mem, _, n, cs, ret => SigLeft H Q n.toNat (dgAt cs 0) (dgAt cs 4) (cs.getD 8 0#64) (recAt mem ret)
  | k + 3, mem, _, n, cs, ret =>
      if k < items then ItemAt H Q budget (k + 3) mem (Cx.of cs) (Ac.of cs) ret
      else if k + 3 = rTree then ∀ i, LeftOf H (dgAt cs 0) n.toNat i → Under32 H Q i (dgAt cs 4) (dgAt cs 8) n.toNat (recAt mem (mem ret).1) (recAt mem (mem ret).2)
      else if k + 3 = rNest then ∀ i, LeftOf H (dgAt cs 0) n.toNat i → Rises H Q i (dgAt cs 4) (dgAt cs 8) (n.toNat + 1) (recAt mem (mem ret).1) (recAt mem (mem ret).2)
      else Lone H Q (cs.getD 0 0#64).toNat n.toNat (dgAt cs 1) (dgAt cs 5) (recAt mem ret)

abbrev stepContracts := stepContractsAt H Q none

#assert_std_axioms RunAt.halt RunAt.more ItemAt.next

end PanZk.Zkvm.SolanaSquared.Book
