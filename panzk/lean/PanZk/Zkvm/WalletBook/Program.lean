-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Program

/-!
# The wallets' book

What a proof of it says of `pre_root` is `PanZk.Bushel.PqQuorumWallet.Says`: `pre_root` is the digest of a leg, and the wallet that the leg's account stands at makes a step in it. The regions `1` to `16` check signatures
(`PanZk.Zkvm.MlDsaBook`). The others open of the wallet what the step asks for, and no more:

| Region | What it does |
|---|---|
| `leg` (`0`) | opens `pre_root` on a leg, and its two commitments on the digests they are of; checks the table of roots |
| `quorum` | a device of a list whose digest is known: whether it signed, and how many did |
| `slots` | a slot of the old list and of the new one: as it was, cleared, or with a new request; and the request that is finished |
| `guard`, `release`, `climb` | a guardian, and the release it made of the request's event: the leaf of its seed, and the way up to its root |
| `form`, `kids` | a node of the recovery formula, and one of its children |
| `byDevices`, `byPoster`, `byGuardians` | a step, by who agrees to it |

The memory's first cells are the leg's blocks and what the commitments are of; everything else is where the prover put it.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book (Word DW dwAt readD allocD sameD muxD hashD chainM)

set_option autoImplicit false

def cQuorum : Word := 17#64
def cSlots : Word := 18#64
def cGuard : Word := 19#64
def cRelease : Word := 20#64
def cClimb : Word := 21#64
def cForm : Word := 22#64
def cKids : Word := 23#64
/-- The first of the three steps' regions: `24` by the devices, `25` by a poster, `26` by the guardians. -/
def cSteps : Word := 24#64

/-- Where the table of roots is. -/
def cRoots : Word := 64#64

def digestAt (p : W .u64) (k : Nat) : SemM DW := do
  let a ← addKW p (BitVec.ofNat 64 k)
  readD a

def zeroD (zero : W .u64) : DW := ⟨zero, zero, zero, zero⟩

/-- `1` when `m`, else `0`. -/
def oneIf (one zero : W .u64) (m : W .mask) : SemM (W .u64) := muxW m one zero

/-- `x + 1`, which is not `0`. -/
def succW (one : W .u64) (x : W .u64) : SemM (W .u64) := do
  let y ← x +w one
  let ok ← neZeroW y
  requireW ok
  pure y

/-- What a step has: the leg's digest, whether it moves anything and its slot; the policy's digest; the digests of the devices and of the slots with the counters, before and after. -/
structure SW where
  d : DW
  funds : W .mask
  slot : W .u64
  policy : DW
  keys : DW
  slots : DW
  rest : DW
  keys' : DW
  slots' : DW
  rest' : DW

def SW.wires (s : SW) : List (W .u64) :=
  s.d.wires ++ ([(⟨s.funds.id⟩ : W .u64), s.slot] ++ (s.policy.wires ++ (s.keys.wires ++ (s.slots.wires ++ (s.rest.wires ++ (s.keys'.wires ++ (s.slots'.wires ++ s.rest'.wires)))))))

/-- Where a step's region finds them. -/
def sw : SW where
  d := dwAt 2
  funds := ⟨6⟩
  slot := ⟨7⟩
  policy := dwAt 8
  keys := dwAt 12
  slots := dwAt 16
  rest := dwAt 20
  keys' := dwAt 24
  slots' := dwAt 28
  rest' := dwAt 32

/-- `0`. Cells `0 .. 15`: the leg's blocks. `16`: the policy's digest; `18, 20, 22`: the devices', the slots', the counters before; `24, 26, 28`: after; `30`: the step, by its region, and what it is given. -/
def legProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let zero ← constW 0#64
  let one ← constW 1#64
  let z := zeroD zero
  let tx ← digestAt zero 0
  let key ← digestAt zero 2
  let com ← digestAt zero 4
  let mv ← digestAt zero 6
  let before ← digestAt zero 8
  let vk ← digestAt zero 10
  let inst ← digestAt zero 12
  let tail ← digestAt zero 14
  let r ← chainM z [tx, key, com, ⟨mv.a, mv.b, mv.c, zero⟩, before, vk, inst, ⟨one, tail.b, tail.c, zero⟩]
  sameD r pre
  let lam ← neZeroW mv.a
  let as ← neZeroW mv.b
  let am ← neZeroW mv.c
  let other ← as &&w am
  let funds ← lam ||w other
  let policy ← digestAt zero 16
  let keys ← digestAt zero 18
  let slots ← digestAt zero 20
  let rest ← digestAt zero 22
  let keys' ← digestAt zero 24
  let slots' ← digestAt zero 26
  let rest' ← digestAt zero 28
  let tag ← constW 22#64
  let b ← chainM z [policy, keys, slots, rest, ⟨tag, zero, zero, zero⟩]
  sameD b before
  let a ← chainM z [policy, keys', slots', rest', ⟨tag, zero, zero, zero⟩]
  sameD a com
  let t ← constW cRoots
  let first ← consReadW t.toConsPtr
  requireEqW first.1 one
  let kz ← constW cZeta
  let top ← constW 128#64
  let _ ← callW kz t zero [top]
  let what ← constW 30#64
  let s ← consReadW what.toConsPtr
  let k ← constW cSteps
  let least ← k <=w s.1
  requireW least
  let _ ← callW s.1 s.2 zero ({ d := pre, funds, slot := tail.c, policy, keys, slots, rest, keys', slots', rest' } : SW).wires
  let x ← allocD pre
  let e ← consAllocW x.fromHashPtr zero
  pure (⟨e.id⟩ : W .u64)

/-- `17`: the device at `arg0`, of `arg1` that are left, and whether its signature is at the place beside it. Carried: the digest of the list so far and what it is in the end; how many signed so far and how many have to;
the message; and, when one alone may sign, how far away that one is. -/
def quorumProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let goal : DW := dwAt 6
  let c ← carryInW 8
  let need ← carryInW 9
  let d : DW := dwAt 12
  let far ← carryInW 14
  let alone ← carryInW 15 .mask
  let zero ← constW 0#64
  let one ← constW 1#64
  let dev ← digestAt p 0
  let q ← addKW p 2#64
  let s ← consReadW q.toConsPtr
  let on ← neZeroW s.1
  let here ← far === zero
  withGuard alone (requireEqW on here)
  let ks ← constW cSig
  let t ← constW cRoots
  let _ ← withGuard on (callW ks s.2 t (dev.wires ++ d.wires))
  let up ← oneIf one zero on
  let c' ← c +w up
  let acc' ← hashD acc dev
  let n' ← n -w one
  let more ← neZeroW n'
  let last ← ~w more
  withGuard last (do
    sameD acc' goal
    requireLeW need c')
  let p' ← addKW p 4#64
  let far' ← far -w one
  loopW cQuorum more p' n' (acc'.wires ++ (goal.wires ++ ([c', need] ++ (d.wires ++ [far', (⟨alone.id⟩ : W .u64)])))) zero

/-- The digest of a list of devices with these numbers before it, of which `need` signed `d`; `alone`: the one at `far`, and no other. `n` is not `0`. -/
def listM (p n : W .u64) (acc goal : DW) (need : W .u64) (d : DW) (far : W .u64) (alone : W .mask) : SemM Unit := do
  let zero ← constW 0#64
  let some_ ← neZeroW n
  requireW some_
  let k ← constW cQuorum
  let _ ← callW k p n (acc.wires ++ (goal.wires ++ ([zero, need] ++ (d.wires ++ [far, (⟨alone.id⟩ : W .u64)]))))
  pure ()

/-- What `slots` is told: whether all requests go; whether one is posted at the place; whether the one there is finished; how far the place is; the request's lane, slot and devices; and the count of the slot at the place, with the sum of as many of it as slots are behind. A posted request's lane is its place and that sum in the end, one for each slot. -/
structure CW where
  clear : W .mask
  post : W .mask
  want : W .mask
  far : W .u64
  lane : W .u64
  at_ : W .u64
  keys : DW
  count : W .u64
  sum : W .u64

def CW.wires (c : CW) : List (W .u64) :=
  [(⟨c.clear.id⟩ : W .u64), ⟨c.post.id⟩, ⟨c.want.id⟩, c.far, c.lane, c.at_] ++ (c.keys.wires ++ [c.count, c.sum])

/-- `18`: the slot at `arg0`, of `arg1` that are left. Carried: the digests of the old list and of the new one so far, and in the end; `CW`. -/
def slotsProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let new : DW := dwAt 6
  let goal : DW := dwAt 10
  let goal' : DW := dwAt 14
  let c : CW := { clear := ⟨18⟩, post := ⟨19⟩, want := ⟨20⟩, far := ⟨21⟩, lane := ⟨22⟩, at_ := ⟨23⟩, keys := dwAt 24, count := ⟨28⟩, sum := ⟨29⟩ }
  let zero ← constW 0#64
  let one ← constW 1#64
  let b ← digestAt p 0
  let k ← digestAt p 2
  let has ← b.a === one
  let hasNo ← b.a === zero
  let kind ← has ||w hasNo
  requireW kind
  let acc₁ ← hashD acc b
  let acc₂ ← withGuard has (hashD acc₁ k)
  let acc' ← muxD has acc₂ acc₁
  let here ← c.far === zero
  let fin ← here &&w c.want
  withGuard fin (do
    requireW has
    requireEqW b.c c.lane
    requireEqW b.d c.at_
    sameD k c.keys)
  let put ← here &&w c.post
  let next ← b.b +w one
  let sum' ← c.sum +w c.count
  withGuard put (do
    let ok ← neZeroW next
    requireW ok
    requireEqW b.b c.count)
  withGuard c.post (requireLeW c.sum sum')
  let keep ← ~w c.clear
  let old ← has &&w keep
  let now ← put ||w old
  let tag ← oneIf one zero now
  let u ← muxW put next b.b
  let v₁ ← muxW old b.c zero
  let v ← muxW put c.lane v₁
  let w₁ ← muxW old b.d zero
  let w ← muxW put c.at_ w₁
  let k' ← muxD put c.keys k
  let new₁ ← hashD new ⟨tag, u, v, w⟩
  let new₂ ← withGuard now (hashD new₁ k')
  let new' ← muxD now new₂ new₁
  let n' ← n -w one
  let more ← neZeroW n'
  let last ← ~w more
  withGuard last (do
    sameD acc' goal
    sameD new' goal'
    withGuard c.post (requireEqW sum' c.lane))
  let p' ← addKW p 4#64
  let far' ← c.far -w one
  loopW cSlots more p' n' (acc'.wires ++ (new'.wires ++ (goal.wires ++ (goal'.wires ++ ({ c with far := far', sum := sum' } : CW).wires)))) zero

/-- The slots' digest after, from the slots at `p` that have the digest `goal`. -/
def slotsM (p n : W .u64) (goal goal' : DW) (c : CW) : SemM Unit := do
  let zero ← constW 0#64
  let z := zeroD zero
  let some_ ← neZeroW n
  let _ ← withGuard some_ (do
    let k ← constW cSlots
    callW k p n (z.wires ++ (z.wires ++ (goal.wires ++ (goal'.wires ++ c.wires)))))
  let none_ ← ~w some_
  withGuard none_ (do
    sameD goal z
    sameD goal' z)

/-- `19`: the guardian at `arg0`, of `arg1` that are left. Carried: the digest of the list so far and in the end; the event's lane; where it is said, a cell for each guardian, whether it released the event. -/
def guardProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let goal : DW := dwAt 6
  let lane ← carryInW 8
  let r ← carryInW 9
  let zero ← constW 0#64
  let one ← constW 1#64
  let g ← digestAt p 0
  let root ← digestAt p 2
  let q ← addKW p 4#64
  let s ← consReadW q.toConsPtr
  let on ← neZeroW s.1
  let said ← consReadW r.toConsPtr
  let up ← oneIf one zero on
  requireEqW said.1 up
  let k ← constW cRelease
  let _ ← withGuard on (callW k s.2 lane (g.wires ++ root.wires))
  let acc₁ ← hashD acc g
  let acc' ← hashD acc₁ root
  let n' ← n -w one
  let more ← neZeroW n'
  let last ← ~w more
  withGuard last (sameD acc' goal)
  let p' ← addKW p 8#64
  let r' ← addKW r 1#64
  loopW cGuard more p' n' (acc'.wires ++ (goal.wires ++ [lane, r'])) zero

/-- `x` shifted up by `k` bits and `y` down by `64 - k`: a word that begins in the middle of `y`. -/
def acrossW (k : Nat) (y x : W .u64) : SemM (W .u64) := do
  let a ← shrW y (UInt8.ofNat (64 - k))
  let b ← shlW x (UInt8.ofNat k)
  a ^w b

/-- The sponge writes consecutive cells even when the output pointer is odd.
The second half of an arena hash record would instead be at `p ^^^ 1`. -/
def readSpongeD (p : W .u64) : SemM DW := do
  let a ← consReadW p.toConsPtr
  let q ← addKW p 1#64
  let b ← consReadW q.toConsPtr
  pure ⟨a.1, a.2, b.1, b.2⟩

/-- `20`: the release at `arg0` of the event of the lane `arg1`, by the guardian that is carried. Cells: the seed, `0 .. 3`; the hash of its key, `4`; its index and where its path is, `6`; what the two hashes give, `16` and `32`. -/
def releaseProg : SemM (W .u64) := do
  let p ← arg0W
  let lane ← arg1W
  let g : DW := dwAt 2
  let root : DW := dwAt 6
  let zero ← constW 0#64
  let one ← constW 1#64
  let stop ← constW 0x8000000000000000#64
  let ks ← constW cSponge
  let seed ← cellsW p 0 4
  let o₁ ← addKW p 16#64
  let _ ← callW ks zero one (seed ++ [one] ++ List.replicate 7 zero ++ [stop] ++ List.replicate 8 zero ++ [zero, zero, o₁])
  let h ← readSpongeD o₁
  let key ← digestAt p 4
  let q ← addKW p 6#64
  let at_ ← consReadW q.toConsPtr
  requireLtW at_.1 g.d
  let w₀ ← constW 0x2f32762f72747170#64
  let w₁ ← constW 0x61656c2d746f6c73#64
  let m₂ ← shlW g.a 8
  let c₂ ← constW 0x7170000000000066#64
  let w₂ ← m₂ ^w c₂
  let w₃ ← constW 0x6c732f31762f7274#64
  let c₄ ← constW 0x746f#64
  let m₄ ← shlW g.b 16
  let w₄ ← c₄ ^w m₄
  let w₅ ← acrossW 16 g.b g.c
  let w₆ ← acrossW 16 g.c lane
  let l₇ ← shrW lane 48
  let s₇ ← shlW h.a 48
  let w₇ ← l₇ ^w s₇
  let w₈ ← acrossW 48 h.a h.b
  let w₉ ← acrossW 48 h.b h.c
  let w₁₀ ← acrossW 48 h.c h.d
  let w₁₁ ← acrossW 48 h.d key.a
  let w₁₂ ← acrossW 48 key.a key.b
  let w₁₃ ← acrossW 48 key.b key.c
  let w₁₄ ← acrossW 48 key.c key.d
  let k₁₅ ← shrW key.d 16
  let c₁₅ ← constW 0x0001000000000000#64
  let w₁₅ ← k₁₅ ^w c₁₅
  let o₂ ← addKW p 32#64
  let _ ← callW ks zero one ([w₀, w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀, w₁₁, w₁₂, w₁₃, w₁₄, w₁₅, stop] ++ List.replicate 8 zero ++ [zero, zero, o₂])
  let leaf ← readSpongeD o₂
  let kc ← constW cClimb
  let _ ← callW kc at_.2 g.d (at_.1 :: (leaf.wires ++ root.wires))
  pure zero

/-- `21`: a level of a schedule's tree, `arg1` nodes wide, with the sibling at `arg0` and what their hash gives after it. Carried: the node's place, the node, the root. -/
def climbProg : SemM (W .u64) := do
  let p ← arg0W
  let width ← arg1W
  let i ← carryInW 0
  let h : DW := dwAt 3
  let root : DW := dwAt 7
  let zero ← constW 0#64
  let one ← constW 1#64
  let more ← one <w width
  let top ← ~w more
  withGuard top (sameD h root)
  let kc ← constW cClimb
  let r ← withGuard more (do
    let o ← digestAt p 0
    let odd ← bit0W i
    let even ← ~w odd
    let w₁ ← width -w one
    let end_ ← w₁ <=w i
    let unpaired ← even &&w end_
    withGuard unpaired (sameD o h)
    let l ← muxD odd o h
    let r ← muxD odd h o
    let t₀ ← constW 0x2f31762f72747170#64
    let t₁ ← constW 0x65646f6e#64
    let a₁ ← shlW l.a 32
    let m₁ ← a₁ ^w t₁
    let m₂ ← acrossW 32 l.a l.b
    let m₃ ← acrossW 32 l.b l.c
    let m₄ ← acrossW 32 l.c l.d
    let m₅ ← acrossW 32 l.d r.a
    let m₆ ← acrossW 32 r.a r.b
    let m₇ ← acrossW 32 r.b r.c
    let m₈ ← acrossW 32 r.c r.d
    let b₉ ← shrW r.d 32
    let c₉ ← constW 0x0000000100000000#64
    let m₉ ← b₉ ^w c₉
    let stop ← constW 0x8000000000000000#64
    let ks ← constW cSponge
    let out ← addKW p 2#64
    let _ ← callW ks zero one ([t₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉] ++ List.replicate 6 zero ++ [stop] ++ List.replicate 8 zero ++ [zero, zero, out])
    let up ← readSpongeD out
    let p' ← addKW p 16#64
    let half ← shrW width 1
    let low ← lowW 1 width
    let width' ← half +w low
    let i' ← shrW i 1
    callNextW kc p' width' (i' :: (up.wires ++ root.wires)))
  muxW more r zero

/-- What a node or some children come to: a number, where the list goes on, and its digest so far. -/
def toldM (v next : W .u64) (acc : DW) : SemM (W .u64) := do
  let x ← allocD acc
  let y ← consAllocW next x.fromHashPtr
  let e ← consAllocW v y.fromConsPtr
  pure ⟨e.id⟩

def tellM (e : W .u64) : SemM (W .u64 × W .u64 × DW) := do
  let a ← consReadW e.toConsPtr
  let b ← consReadW a.2.toConsPtr
  let acc ← readD b.2
  pure (a.1, b.1, acc)

/-- `22`: the node of the formula at `arg0`, `arg1` slots after the request. Carried: the digest of the list so far; where the guardians' releases are said, and how many guardians there are. It comes to `1` or `0`. -/
def formProg : SemM (W .u64) := do
  let p ← arg0W
  let el ← arg1W
  let acc : DW := dwAt 2
  let r ← carryInW 4
  let g ← carryInW 5
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let b ← digestAt p 0
  let next ← addKW p 2#64
  let acc₁ ← hashD acc b
  let is0 ← b.a === zero
  let is1 ← b.a === one
  let is2 ← b.a === two
  let k₁ ← is0 ||w is1
  let kind ← k₁ ||w is2
  requireW kind
  let there ← b.b <w g
  let reads ← is0 &&w there
  let at_ ← r +w b.b
  let said ← withGuard reads (consReadW at_.toConsPtr)
  let late ← b.b <=w el
  let v₁ ← oneIf one zero late
  let some_ ← neZeroW b.c
  let calls ← is2 &&w some_
  let kk ← constW cKids
  let t ← withGuard calls (do
    let e ← callW kk next b.c (acc₁.wires ++ [el, r, g, zero])
    tellM e)
  let enough ← b.b <=w t.1
  let v₂ ← oneIf one zero enough
  let u ← muxW is1 v₁ v₂
  let v ← muxW is0 said.1 u
  let next' ← muxW calls t.2.1 next
  let acc' ← muxD calls t.2.2 acc₁
  toldM v next' acc'

/-- `23`: the child at `arg0`, of `arg1` that are left. Carried: the digest so far; the slots since the request; where the releases are said, and how many guardians there are; and how many children hold so far. -/
def kidsProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let el ← carryInW 4
  let r ← carryInW 5
  let g ← carryInW 6
  let c ← carryInW 7
  let one ← constW 1#64
  let k ← constW cForm
  let e ← callW k p el (acc.wires ++ [r, g])
  let t ← tellM e
  let c' ← c +w t.1
  let n' ← n -w one
  let more ← neZeroW n'
  let last ← ~w more
  let ks ← constW cKids
  let u ← withGuard more (callW ks t.2.1 n' (t.2.2.wires ++ [el, r, g, c']))
  let v ← withGuard last (toldM c' t.2.1 t.2.2)
  muxW more u v

/-! ## The steps -/

/-- A keyset a wallet may get, at `p`: its numbers, then its devices. `keys` is its digest. -/
def newKeysM (p : W .u64) (keys : DW) (d : DW) : SemM Unit := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let no ← falseW
  let q ← digestAt p 0
  requireLeW one q.a
  requireLeW q.a q.c
  requireLeW one q.b
  requireLeW q.b q.c
  let head ← hashD (zeroD zero) ⟨q.a, q.b, q.c, zero⟩
  let l ← addKW p 4#64
  listM l q.c head keys zero d zero no

/-- `24`: a step that the devices in force agree to. Cells from `arg0` on: which, `0` a payment, `1` a freeze, `2` its end, `3` other devices, `4` the end of all requests, and where the slots are; where the devices are, and
the new ones. -/
def byDevicesProg : SemM (W .u64) := do
  let p ← arg0W
  let zero ← constW 0#64
  let one ← constW 1#64
  let s := sw
  let a ← consReadW p.toConsPtr
  let p₁ ← addKW p 1#64
  let b ← consReadW p₁.toConsPtr
  let two ← constW 2#64
  let three ← constW 3#64
  let four ← constW 4#64
  let pays ← a.1 === zero
  let freezes ← a.1 === one
  let thaws ← a.1 === two
  let rotates ← a.1 === three
  let cancels ← a.1 === four
  let known ← a.1 <=w four
  requireW known
  withGuard s.funds (requireW pays)
  withGuard pays (requireEqW s.rest.c zero)
  withGuard thaws (requireEqW s.rest.c one)
  -- The counters after.
  let e₁ ← oneIf one zero rotates
  let ke ← s.rest.a +w e₁
  let e₂ ← oneIf one zero freezes
  let fe ← s.rest.b +w e₂
  requireLeW s.rest.a ke
  requireLeW s.rest.b fe
  let f₁ ← muxW thaws zero s.rest.c
  let f ← muxW freezes one f₁
  sameD s.rest' ⟨ke, fe, f, s.rest.d⟩
  -- The devices after, and the slots.
  let stays ← ~w rotates
  withGuard stays (sameD s.keys' s.keys)
  withGuard rotates (newKeysM b.2 s.keys' s.d)
  let clears ← rotates ||w cancels
  let same ← ~w clears
  withGuard same (sameD s.slots' s.slots)
  let no ← falseW
  withGuard clears (slotsM a.2 s.rest.d s.slots s.slots' { clear := clears, post := no, want := no, far := zero, lane := zero, at_ := zero, keys := zeroD zero, count := zero, sum := zero })
  -- Who agrees.
  let q ← digestAt b.1 0
  let need ← muxW freezes q.b q.a
  let head ← hashD (zeroD zero) ⟨q.a, q.b, q.c, zero⟩
  let l ← addKW b.1 4#64
  listM l q.c head s.keys need s.d zero no
  pure zero

/-- The policy at `p`: the digests of its guardians, posters and formula, and its numbers. -/
def policyM (p : W .u64) (policy : DW) : SemM (DW × DW × DW × DW) := do
  let zero ← constW 0#64
  let g ← digestAt p 0
  let o ← digestAt p 2
  let f ← digestAt p 4
  let n ← digestAt p 6
  let h ← chainM (zeroD zero) [g, o, f, ⟨n.a, n.b, n.c, zero⟩]
  sameD h policy
  pure (g, o, f, n)

/-- `25`: a poster asks for other devices. Cells from `arg0` on: its place, and where the new devices are; where the policy is, and the posters; where the slots are, and the request's lane; the count of the slot; `4`: the new devices' digest. -/
def byPosterProg : SemM (W .u64) := do
  let p ← arg0W
  let zero ← constW 0#64
  let one ← constW 1#64
  let yes ← trueW
  let no ← falseW
  let s := sw
  let still ← ~w s.funds
  requireW still
  let a ← consReadW p.toConsPtr
  let p₁ ← addKW p 1#64
  let b ← consReadW p₁.toConsPtr
  let p₂ ← addKW p 2#64
  let c ← consReadW p₂.toConsPtr
  let p₃ ← addKW p 3#64
  let e ← consReadW p₃.toConsPtr
  let keys ← digestAt p 4
  sameD s.rest' s.rest
  sameD s.keys' s.keys
  newKeysM a.2 keys s.d
  let pol ← policyM b.1 s.policy
  listM b.2 pol.2.2.2.b (zeroD zero) pol.2.1 one s.d a.1 yes
  requireLtW a.1 s.rest.d
  slotsM c.1 s.rest.d s.slots s.slots' { clear := no, post := yes, want := no, far := a.1, lane := c.2, at_ := s.slot, keys, count := e.1, sum := a.1 }
  pure zero

/-- `26`: the guardians' releases finish a request. Cells from `arg0` on: its place, and where the slots are; where the policy is, and the guardians; where the formula is, and where the releases are said; the request's lane
and slot. -/
def byGuardiansProg : SemM (W .u64) := do
  let p ← arg0W
  let zero ← constW 0#64
  let one ← constW 1#64
  let yes ← trueW
  let no ← falseW
  let s := sw
  let still ← ~w s.funds
  requireW still
  let a ← consReadW p.toConsPtr
  let p₁ ← addKW p 1#64
  let b ← consReadW p₁.toConsPtr
  let p₂ ← addKW p 2#64
  let c ← consReadW p₂.toConsPtr
  let p₃ ← addKW p 3#64
  let r ← consReadW p₃.toConsPtr
  let ke ← succW one s.rest.a
  sameD s.rest' ⟨ke, s.rest.b, s.rest.c, s.rest.d⟩
  requireLtW a.1 s.rest.d
  slotsM a.2 s.rest.d s.slots s.slots' { clear := yes, post := no, want := yes, far := a.1, lane := r.1, at_ := r.2, keys := s.keys', count := zero, sum := zero }
  let pol ← policyM b.1 s.policy
  let due ← r.2 +w pol.2.2.2.c
  requireLeW r.2 due
  requireLeW due s.slot
  let el ← s.slot -w r.2
  let some_ ← neZeroW pol.2.2.2.a
  let z := zeroD zero
  let _ ← withGuard some_ (do
    let k ← constW cGuard
    callW k b.2 pol.2.2.2.a (z.wires ++ (pol.1.wires ++ [r.1, c.2])))
  let none_ ← ~w some_
  withGuard none_ (sameD pol.1 z)
  let kf ← constW cForm
  let e ← callW kf c.1 el (z.wires ++ [c.2, pol.2.2.2.a])
  let t ← tellM e
  sameD t.2.2 pol.2.2.1
  requireEqW t.1 one
  pure zero

/-! ## The book -/

def legSrc : SemSrc := SemM.regionC 0 "wallet_leg" 1 4 legProg
def quorumSrc : SemSrc := SemM.regionC 17 "wallet_quorum" 1 16 quorumProg
def slotsSrc : SemSrc := SemM.regionC 18 "wallet_slots" 1 28 slotsProg
def guardSrc : SemSrc := SemM.regionC 19 "wallet_guard" 1 10 guardProg
def releaseSrc : SemSrc := SemM.regionC 20 "wallet_release" 1 8 releaseProg
def climbSrc : SemSrc := SemM.regionC 21 "wallet_climb" 1 9 climbProg
def formSrc : SemSrc := SemM.regionC 22 "wallet_form" 1 6 formProg
def kidsSrc : SemSrc := SemM.regionC 23 "wallet_kids" 1 8 kidsProg
def byDevicesSrc : SemSrc := SemM.regionC 24 "wallet_by_devices" 1 34 byDevicesProg
def byPosterSrc : SemSrc := SemM.regionC 25 "wallet_by_poster" 1 34 byPosterProg
def byGuardiansSrc : SemSrc := SemM.regionC 26 "wallet_by_guardians" 1 34 byGuardiansProg

/-- **The wallets' book.** -/
def walletBook : SemBook where
  name := "pq_wallet_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := legSrc :: (mldsaSrcs ++ [quorumSrc, slotsSrc, guardSrc, releaseSrc, climbSrc, formSrc, kidsSrc, byDevicesSrc, byPosterSrc, byGuardiansSrc])

/-- No argument words and no outputs: what it says is of `pre_root` alone. -/
def walletAbi : StateAbi := ⟨0, 0⟩

end PanZk.Zkvm.WalletBook
