-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryLeg
import PanZk.Zkvm.DirectoryEditChild.Trees
import PanZk.Zkvm.GiftBoard

/-!
# The four programs of the gifts that the directory's account holds

Each is a leg of the account that the directory, the studio and the credential doors share. It opens the account down to the
root of the board (`GiftBoard`) and the word of what is held, takes one leaf from what the act finds to what it leaves on one path
of 64 siblings, and commits the account with those two changed and everything else as it was.

* `gift_lock`: the value comes in. The transaction is of the payer's leg and this one, its salt the open leaf, so whoever signs
  for the payer (an account's key, or the owner of a note) signs these terms. The refund note opens to the whole value.
* `gift_approve`: before the term. The receiver of web names, whose pin is the last block of the web policy in the directory's
  authority, proved that the web account behind `policy` published the challenge of a
  registration whose fee nullifier is the approved leaf. So the web account's word names the gift, the note it pays, that
  note's record and the key that the release seats seal to. The note opens to the gift's value.
* `gift_graduate`: the approved note is paid, for the seed that the seats released, or for none from the term on: seats that are silent hold
  a claimant up for that long and no longer.
* `gift_refund`: from the term on, the sender's note is paid. Nobody signs.

**Which note is paid.** A payment into notes has the salt `shieldSalt note nonce`, and Solana recomputes it from the notes that the
pool's leg makes (`dsig-solana-wire/src/claim_run/shielded.rs`, `Body::Shield`). The two ways out require the transaction to be of
that salt, this account and the account of notes, in that order, with no exits. The digest of a transaction does not say its fee, so the note
that is paid is opened here (`noteM`): it is of lamports, and of the gift's value exactly, which leaves nothing over.

**What these programs do not say.** That `Terms.notes` is the network's own account of notes, and that the records whose digests are `memo` and
`backMemo` are published: members must check both outside this book. Claimants must check the account too.
-/
namespace PanZk.Zkvm.SolanaSquared.GiftLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Wire commitM limbM siblings requireChildM)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Node checkCanonicalM)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (ts12Hash32M framedSegs hashRegisterM commitD50M SegW)

set_option autoImplicit false

inductive Kind where
  | lock | approve | graduate | refund
deriving BEq, DecidableEq

def Kind.name : Kind → String
  | .lock => "gift_lock"
  | .approve => "gift_approve"
  | .graduate => "gift_graduate"
  | .refund => "gift_refund"

/-- The heap's prefix, as blocks of four words:
`0` transaction, `1` this account, `2` ⟨count, slot, base of the child, 0⟩, `3..6` the terms of the key (authority and the pins of the
edit, gate and studio receivers), `8` the directory's state, `9` studio, `10` doors, `11` instance, `12..19` the metadata
(`17` = ⟨slot, held⟩, `18` = root of the board), `20..27` the gift's terms, `28..30` the note that is approved, its record and the
seats' key, `31` the payer of a lock or the seed of a graduation, `54`, `55` the opening of the note that is
paid, approved or reserved for a refund (its owner, and three words of salt), `32..43` an approval's identity, salt and registration, `44..53` the authority down to the pin of the receiver of web names,
`64..127` the siblings from the leaf up. -/
structure Laid where
  zero : Wire
  w : Nat → Wire

def Laid.b (x : Laid) (i : Nat) : DW := ⟨x.w (4 * i), x.w (4 * i + 1), x.w (4 * i + 2), x.w (4 * i + 3)⟩
def Laid.z (x : Laid) : DW := ⟨x.zero, x.zero, x.zero, x.zero⟩
/-- Fifty bytes, as blocks `i` and `i + 1` without the last word. -/
def Laid.node (x : Laid) (i : Nat) : Node := ⟨x.b i, x.w (4 * i + 4), x.w (4 * i + 5), x.w (4 * i + 6)⟩

def Laid.slot (x : Laid) : Wire := x.w 9
def Laid.held (x : Laid) : Wire := x.w 69
def Laid.value (x : Laid) : Wire := x.w 108
def Laid.expires (x : Laid) : Wire := x.w 109

def blocksRead : Nat := 128

def layM : SemM Laid := do
  let zero ← constW 0#64
  let words := (← cellsM zero (2 * blocksRead)).toArray
  return ⟨zero, fun i => words[i]?.getD zero⟩

/-- The account with the root of the board and the word of what is held given. -/
def accountM (x : Laid) (config root : DW) (held : Wire) : SemM DW := do
  let m ← chainM x.z [x.b 12, x.b 13, x.b 14, x.b 15, x.b 16, ⟨x.w 68, held, x.zero, x.zero⟩, root, x.b 19]
  let d ← hashD (x.b 8) m
  commitM d (x.b 9) (x.b 10) config

/-- The account's key and state are the ones that this run is of. -/
def openM (x : Laid) : SemM DW := do
  let config ← chainM x.z [x.b 3, x.b 4, x.b 5, x.b 6]
  sameD config (dwAt 6)
  sameD (← accountM x config (x.b 18) x.held) (dwAt 2)
  return config

/-- The transaction of two legs, in this order, without exits. -/
def twoLegsM (z salt one two : DW) : SemM DW := do
  let s ← hashD salt z
  let a ← hashD z s
  let b ← hashD a one
  hashD b two

/-- The salt of a payment that makes one note (`shielded_note::shield_salt`). -/
def shieldSaltM (note : DW) (nonce zero : Wire) : SemM DW :=
  ts12Hash32M (framedSegs "solana-squared.shield/v1" [(32, [.dw note]), (8, [.u64 nonce])]) zero

/-- Words `p`, `l` eight bits further on: what `p` left of its top bytes, then each word's lowest byte on top. -/
def joinsM : Wire → List Wire → SemM (List Wire)
  | _, [] => pure []
  | p, y :: l => do
    let a ← shrW p 8
    let b ← shlW y 56
    let c ← orW a b
    return c :: (← joinsM y l)

/-- The commitment of a note of lamports (`DrgPool5Note::commitment`): one block of the tag, the asset, the amount, the owner, no role, the salt. -/
def noteM (value : Wire) (owner : DW) (s0 s1 s2 zero : Wire) : SemM DW := do
  let tag ← constW 0x01354e50475244#64
  let pad ← constW 0x9f#64
  let l ← joinsM zero ([zero, zero, zero, value] ++ owner.wires ++ [zero, zero, zero, zero, s0, s1, s2, pad])
  let o ← Book.permW (tag :: l ++ List.replicate 8 zero)
  return ⟨o.getD 0 zero, o.getD 1 zero, o.getD 2 zero, o.getD 3 zero⟩

/-- `note` is of this gift's value. -/
def ofValueM (x : Laid) (note : DW) : SemM Unit := do
  sameD (← noteM x.value (x.b 54) (x.w 220) (x.w 221) (x.w 222) x.zero) note

def termsM (x : Laid) : SemM DW :=
  chainM x.z [x.b 20, x.b 21, x.b 22, x.b 23, x.b 24, x.b 25, x.b 26, ⟨x.value, x.expires, x.zero, x.zero⟩]

/-- Take the leaf from `prior` to `next` on the same siblings. The root after. -/
def climbM (x : Laid) (prior next : DW) : SemM DW := do
  let at_ ← hashD x.z (x.b 20)
  let r ← limbM prior next at_.a (siblings (fun i => x.b (64 + i)) 0)
  sameD r.1 (x.b 18)
  return r.2

/-- `list` as a spine, the first word first. -/
def spineM : List Wire → Wire → SemM Wire
  | [], t => pure t
  | x :: l, t => do
    let r ← spineM l t
    return (← consAllocW x r).fromConsPtr

/-- What the leg tells the batch: the account after, no act count, the gain in lamports, nothing of another asset, and its place. -/
def tellM (x : Laid) (post : DW) (gain : Wire) : SemM Wire := do
  let root ← allocD post
  let tail ← spineM ([x.zero, gain, x.zero] ++ (x.b 0).wires ++ [x.w 8, x.slot] ++ (x.b 1).wires ++ (x.b 11).wires) x.zero
  return (← consAllocW root.fromHashPtr tail).fromConsPtr

/-- The value of a gift leaves for `note`, and the leaf closes. -/
def payM (x : Laid) (config terms prior note : DW) : SemM Wire := do
  requireLeW x.value x.held
  ofValueM x note
  let salt ← shieldSaltM note (x.w 8) x.zero
  sameD (← twoLegsM x.z salt (x.b 1) (x.b 24)) (x.b 0)
  let root ← climbM x prior (← chainM x.z [terms, terms])
  let held ← subW x.held x.value
  let gain ← subW x.zero x.value
  tellM x (← accountM x config root held) gain

def lockM (x : Laid) : SemM Wire := do
  let config ← openM x
  let terms ← termsM x
  ofValueM x (x.b 25)
  let limit ← constW 0x4000000000000000#64
  requireLtW x.zero x.value
  requireLtW x.value limit
  requireLtW x.held limit
  requireLtW x.slot x.expires
  let leaf ← chainM x.z [terms]
  sameD (← twoLegsM x.z leaf (x.b 31) (x.b 1)) (x.b 0)
  let root ← climbM x x.z leaf
  let held ← addW x.held x.value
  tellM x (← accountM x config root held) x.value

/-- The directory's authority, down to the pin of the receiver of web names, with the naming key and the network's home that
the registration is of (`DirectoryEditChild.editEntryM`, `SolanaSquaredDirectoryLeg.entryM .edit`). -/
def authorityM (x : Laid) : SemM Unit := do
  let toprf ← commitD50M (x.node 38) x.zero
  let home ← commitD50M (x.node 36) x.zero
  let web ← chainM x.z [x.b 48, x.b 49, x.b 50, x.b 51, x.b 52, x.b 53]
  let directory ← chainM x.z [toprf, home, x.b 45, x.b 46, x.b 47, web]
  sameD (← chainM x.z [directory, x.b 44]) (x.b 3)

def approveM (x : Laid) : SemM Wire := do
  let config ← openM x
  authorityM x
  let terms ← termsM x
  requireLtW x.slot x.expires
  ofValueM x (x.b 28)
  sameD (← hashD (x.b 32) (x.b 33)) (x.b 21)
  let next ← chainM x.z [terms, x.b 28, x.b 29, x.b 30]
  let root ← climbM x (← chainM x.z [terms]) next
  let three ← constW 3#64
  let name := x.node 34
  let stmt ← hashRegisterM (x.node 36) (x.node 38) name three (x.b 40) (x.b 41) (x.b 42) (x.w 172) next x.zero
  let settled ← chainM x.z [← commitD50M name x.zero, ← commitD50M stmt x.zero, x.b 32]
  requireChildM (x.w 10) (x.b 53) config x.z settled
  tellM x (← accountM x config root x.held) x.zero

def graduateM (x : Laid) : SemM Wire := do
  let config ← openM x
  let terms ← termsM x
  let opens ← eqD (← hashD (x.b 31) (x.b 20)) (x.b 23)
  let late ← leW x.expires x.slot
  requireW (← orW opens late)
  payM x config terms (← chainM x.z [terms, x.b 28, x.b 29, x.b 30]) (x.b 28)

def refundM (x : Laid) : SemM Wire := do
  let config ← openM x
  let terms ← termsM x
  requireLeW x.expires x.slot
  payM x config terms (← chainM x.z [terms]) (x.b 25)

def entryM (k : Kind) : SemM Wire := do
  let x ← layM
  match k with
  | .lock => lockM x
  | .approve => approveM x
  | .graduate => graduateM x
  | .refund => refundM x

def entryId (k : Kind) : Nat := if k == .approve then 9 else 0

/-- An approval checks a child, with the verifier's nine regions before its own. The others are one region. -/
def book (k : Kind) : SemBook :=
  { name := "ssq_" ++ k.name, hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := (if k == .approve then TransparentMachine.machineBook.srcs else []) ++ [SemM.regionC (entryId k) k.name 1 8 (entryM k)] }

def emit (dir : String) : IO Unit := do
  for k in [Kind.lock, .approve, .graduate, .refund] do
    let b := book k
    unless checkBookCosts b && checkUniqueRegionIds b && (chainedRegions b).isEmpty &&
        b.srcs.any (fun src => src.regionId == entryId k) &&
        b.regions.all (fun r => decide (SemVmLinks.RegionWF b r)) do
      throw (IO.userError s!"invalid {k.name} state book")
    IO.FS.writeBinFile s!"{dir}/{k.name}.semstate" (encodeStateBook b ⟨4, 17⟩)

end PanZk.Zkvm.SolanaSquared.GiftLeg
