-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SamasikaBook.Program
import PanZk.Zkvm.SamasikaBook.Wots

/-!
# The book of a span of blocks

One run takes a chain's header root through any number of blocks to the root of the last one's header. Nothing it reads is
secret, so whoever holds the blocks makes the proof, of as many of them as they like, and a reader of the proof holds none.

**A win is shown, not proved in secret.** A producer's key is the root of a tree with one leaf a slot (`keyDepth` levels: `2^20`
places for each of 64 epochs), bound to the number of that span of epochs. The leaf of a slot is `H ρ w`: `ρ` is the slot's secret and
`w` its one-time signing key (`Wots`). The VRF's output for the slot is `H ρ (H (evalTag slot) seed)`. To make a block the
producer shows `ρ`, the leaf's path, and a signature under `w` of the roots before and after the block. Until then nobody else
can tell whether they win the slot, and afterwards anybody can check it (the indexed VRF of ePrint 2022/993, with its
authentication). A key's leaves are fixed before the epoch's seed is, as the stake table that commits the key is.

**A lane is a block** (`stepProg`, region `3`): it opens the header before under the carried root, moves the clock and the
density, opens the slot's leaf to the producer's key and that key to the stake table, checks the win and the signature, and hands
the next lane the root after. The last lane returns it.

**The tape.** Each block adds to a running digest the ledger's root before and after it, and what an epoch's first block took
in as the stakes of the epoch after its own. That digest is the run's output: whoever joins the ledger's own proofs to a span,
or checks the stakes against L1, lists the same blocks.

Cells of a block's record, from `arg0`: the header before (`0`), the ledger's root after (`20`), the stakes taken (`22`), the
slot with its epoch and place in it (`24`), stake, total, parts and place in the table (`26`), the table's root (`28`), the
slot's secret (`30`), the root of the key's tree (`32`), the one-time key (`34`), the signature's nonce (`36`), the table's
siblings (`38`), the key's (`78`), the signature (`130`), the header's chain of boundary records (`386`). The next block's record is at `388`.
-/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-! ## What the book is about -/

/-- Levels of a key's tree: `2^20` leaves for each of 64 epochs. -/
def keyDepth : Nat := 26

/-- `"SSQ/VRF/KEY"` and the number of the key's span of epochs. -/
def keyTag (period : Word) : Dg := ⟨0x2f4652562f515353#64, 0x59454b#64, period, 0#64⟩

/-- Which span of 64 epochs the epoch `e` is in. -/
def keyPeriod (e : Word) : Word := e >>> 6

/-- The leaf of the slot at place `r` of the epoch `e`, in the tree of a key of that span. -/
def keyPlace (e r : Word) : Word := ((e &&& 63#64) <<< 20) + r

/-- An epoch's slots have a leaf each. -/
theorem epoch_fits : ssqParams.slotsPerEpoch ≤ 2 ^ 20 := by decide

section
variable (H : Comp) (Q : Asked)

/-- What the stake table commits of a key's tree. -/
def vrfKey (root : Dg) (e : Word) : Dg := H root (keyTag (keyPeriod e))

/-- **A draw.** The leaf of the slot (`slot`, at place `r` of the epoch `e`) in the tree of the key at place `i` of the table `stakes`
holds a secret whose output under `seed` is `out`, beside the one-time key `w`; and `out` wins for the key's stake. -/
def Draw (seed stakes : Dg) (slot e r : Word) (out w : Dg) (i : Nat) : Prop :=
  ∃ (ρ root table : Dg) (stake total : Word),
    (Q ρ w ∧ Climb H Q keyDepth (keyPlace e r).toNat (H ρ w) root ∧ Q root (keyTag (keyPeriod e))) ∧
    (Q (vrfKey H root e) ⟨stake, 0#64, 0#64, 0#64⟩ ∧ Climb H Q stakeDepth i (stakeLeaf H (vrfKey H root e) stake) table ∧
      Q table ⟨total, 0#64, 0#64, 0#64⟩ ∧ stakesOf H table total = stakes) ∧
    (Q (evalTag slot) seed ∧ Q ρ (H (evalTag slot) seed) ∧ out = vrfOut H ρ seed slot) ∧
    wins out stake.toNat total.toNat = true

/-- **A lead.** Somebody in the table wins the slot with `out`, and signed `msg` with the slot's one-time key. -/
def Led (seed stakes : Dg) (slot e r : Word) (out msg : Dg) : Prop := ∃ w i, Draw H Q seed stakes slot e r out w i ∧ Signs H w msg

/-- **One block**, from the header `h` under `pre` to `h'` under `post`: the summary steps, a producer in the table won the slot, and
they signed the two roots. `taken` is what the block took in as the stakes of the epoch after its own. -/
structure Link (pre post : Dg) (h h' : Head) (taken : Dg) : Prop where
  before : Opens H Q h pre
  after : Opens H Q h' post
  later : h.clock.b.toNat < h'.clock.b.toNat
  summary : h'.summary = step ssqParams H h.summary ⟨h'.clock.b.toNat, h'.vrf, pre, taken⟩
  filed : Filed H Q pre h h'.clock.b.toNat
  led : ∃ nonce, Q pre post ∧ Q nonce (H pre post) ∧
    Led H Q h'.seed h'.stakes h'.clock.b h'.clock.c h'.clock.d h'.vrf (H nonce (H pre post))

end

/-- What a block shows of the stakes it took in: the new epoch and the stakes, at an epoch's first block; zeros otherwise. -/
def takenShown (h h' : Head) (taken : Dg) : List Dg :=
  if h'.clock.c = h.clock.c then [Dg.zero, Dg.zero] else [taken, ⟨h'.clock.c, 0#64, 0#64, 0#64⟩]

/-- What a block adds to the tape: the ledger's root before and after it, and `takenShown`. -/
def tapeOf (h h' : Head) (taken : Dg) : List Dg := [h.ledger, h'.ledger] ++ takenShown h h' taken

section
variable (H : Comp) (Q : Asked)

/-- `k` blocks from the header under `pre` to the one under `post`, which take the tape from `tape` to `tape'`. -/
def Run : Nat → Dg → Dg → Dg → Dg → Prop
  | 0, pre, tape, post, tape' => pre = post ∧ tape = tape'
  | k + 1, pre, tape, post, tape' => ∃ (mid : Dg) (h h' : Head) (taken : Dg), Link H Q pre mid h h' taken ∧
      ChainIn H Q tape (tapeOf h h' taken) ∧ Run k mid (chainFrom H tape (tapeOf h h' taken)) post tape'

/-- **A span**: at least one block from `pre` to `post`, and the tape of all of them, from the zero digest, as the outputs. -/
def Spanned (pre post : Dg) (outs : List Word) : Prop := ∃ (k : Nat) (tape : Dg), Run H Q (k + 1) pre Dg.zero post tape ∧ outs = tape.words

end

/-! ## The programs -/

/-- The record at cell `c` from `p`. -/
def cellAtM (p : W .u64) (c : Nat) : SemM DW := do
  let q ← addKW p (BitVec.ofNat 64 c)
  readD q

def headAtM (p : W .u64) : SemM HW := do
  let clock ← cellAtM p 0
  let window ← cellAtM p 2
  let seed ← cellAtM p 4
  let nextSeed ← cellAtM p 6
  let stakes ← cellAtM p 8
  let nextStakes ← cellAtM p 10
  let lock ← cellAtM p 12
  let nextLock ← cellAtM p 14
  let vrf ← cellAtM p 16
  let ledger ← cellAtM p 18
  let boundaries ← cellAtM p 386
  pure ⟨clock, window, seed, nextSeed, stakes, nextStakes, lock, nextLock, vrf, ledger, boundaries⟩

/-- The output of the slot's secret under `seed` and the slot's one-time key, for a key of the table `stakes` that wins. -/
def leadM (p : W .u64) (seed stakes : DW) (slot e r zero one : W .u64) : SemM (DW × DW) := do
  let a ← cellAtM p 26
  let table ← cellAtM p 28
  let rho ← cellAtM p 30
  let root ← cellAtM p 32
  let w ← cellAtM p 34
  let ssq ← constW pkTag.a
  let keyw ← constW (keyTag 0#64).b
  let ev ← constW (evalTag 0#64).b
  -- The slot's leaf, in the tree of a key of this span of epochs.
  let kleaf ← hashD rho w
  let mask ← constW 63#64
  let lowE ← e &&w mask
  let i₁ ← shlW lowE 20
  let idx ← i₁ +w r
  let per ← shrW e 6
  let ksibs ← addKW p 78#64
  let kd ← constW (BitVec.ofNat 64 keyDepth)
  let _ ← callW one ksibs kd (idx :: (kleaf.wires ++ root.wires))
  let pk ← hashD root ⟨ssq, keyw, per, zero⟩
  -- The key, in the stake table.
  let leaf ← hashD pk ⟨a.a, zero, zero, zero⟩
  let sibs ← addKW p 38#64
  let levels ← constW (BitVec.ofNat 64 stakeDepth)
  let _ ← callW one sibs levels (a.d :: (leaf.wires ++ table.wires))
  let held ← hashD table ⟨a.b, zero, zero, zero⟩
  sameD held stakes
  let x ← hashD ⟨ssq, ev, slot, zero⟩ seed
  let out ← hashD rho x
  winM out.a a.a a.b a.c zero one
  pure (out, w)

/-- `3`: one block on the header under the carried root, then the next lane's. `arg0` is the block's record, `arg1` the blocks
left, this one counted. Carried: the root and the tape. -/
def stepProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let pre : DW := dwAt 2
  let tape : DW := dwAt 6
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let three ← constW 3#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let h ← headAtM p
  let ledger ← cellAtM p 20
  let taken ← cellAtM p 22
  let t ← cellAtM p 24
  let r₀ ← chainM z h.blocks
  sameD r₀ pre
  let (clock, window) ← clockM h.clock h.window t.a t.b t.c zero one
  -- An epoch's first block moves what was gathered for it into place.
  let same ← t.b === h.clock.c
  let seed ← muxD same h.seed h.nextSeed
  let stakes ← muxD same h.stakes h.nextStakes
  let nextStakes ← muxD same h.nextStakes taken
  let lock ← muxD same h.lock h.nextLock
  let (vrf, w) ← leadM p seed stakes t.a t.b t.c zero one
  -- The next epoch's seed takes this output in only before the cutoff.
  let cut ← constW 688128#64
  let early ← t.c <w cut
  let mixed ← hashD h.nextSeed vrf
  let nextSeed ← muxD early mixed h.nextSeed
  let nextLock ← muxD early pre h.nextLock
  let boundaries ← boundaryM pre h.clock h.boundaries t.a zero
  let h' : HW := ⟨clock, window, seed, nextSeed, stakes, nextStakes, lock, nextLock, vrf, ledger, boundaries⟩
  let r₁ ← chainM z h'.blocks
  -- The producer signed the two roots with the slot's one-time key.
  let nonce ← cellAtM p 36
  let base ← hashD pre r₁
  let m ← hashD nonce base
  let sigs ← addKW p 130#64
  let chains ← constW wotsChains
  let _ ← callW two sigs chains (m.wires ++ z.wires ++ w.wires ++ [zero])
  -- What the block leaves for its reader.
  let o ← muxD same z taken
  let o₀ ← muxW same zero t.b
  let tape' ← chainM tape [h.ledger, ledger, o, ⟨o₀, zero, zero, zero⟩]
  let p' ← addKW p 388#64
  let n' ← n -w one
  let more ← neZeroW n'
  let next ← withGuard more (callNextW three p' n' (r₁.wires ++ tape'.wires))
  let last ← ~w more
  let e ← withGuard last (do
    let root ← allocD r₁
    let c₃ ← consAllocW tape'.d zero
    let c₂ ← consAllocW tape'.c c₃.fromConsPtr
    let c₁ ← consAllocW tape'.b c₂.fromConsPtr
    let c₀ ← consAllocW tape'.a c₁.fromConsPtr
    consAllocW root.fromHashPtr c₀.fromConsPtr)
  muxW more next (⟨e.id⟩ : W .u64)

def stepSrc : SemSrc := SemM.regionC 3 "samasika_step" 1 8 stepProg

/-- `0`: cell `0` holds how many blocks, and where the first one's record is. Carried: the root before. -/
def spanProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let zero ← constW 0#64
  let three ← constW 3#64
  let c ← consReadW zero.toConsPtr
  callW three c.2 c.1 (pre.wires ++ [zero, zero, zero, zero])

def spanSrc : SemSrc := SemM.regionC 0 "samasika_span" 1 4 spanProg

/-- **The book of a span of blocks.** -/
def samasikaSpanBook : SemBook where
  name := "samasika_span_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [spanSrc, pathSrc, wotsSrc, stepSrc]

/-- No argument words; four outputs, the tape. -/
def samasikaSpanAbi : StateAbi := ⟨0, 4⟩

def samasikaSpanStateBook : ByteArray := encodeStateBook samasikaSpanBook samasikaSpanAbi

/-- The outputs behind a returned word. -/
def outsAt (mem : Heap) (ret : Word) : List Word := (List.range 4).map (spineWord mem (mem ret).2)

def spanContracts (H : Comp) (Q : Asked) : BookContracts samasikaSpanBook
  | 0, mem, _, _, cs, ret => Spanned H Q (dgAt cs 0) (recAt mem (mem ret).1) (outsAt mem ret)
  | 1, _, _, n, cs, _ => Climb H Q n.toNat (cs.getD 0 0#64).toNat (dgAt cs 1) (dgAt cs 5)
  | 2, _, _, n, cs, _ => WotsLeft H n (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (cs.getD 12 0#64)
  | 3, mem, _, n, cs, ret => ∃ tape, Run H Q ((n - 1#64).toNat + 1) (dgAt cs 0) (dgAt cs 4) (recAt mem (mem ret).1) tape ∧
      outsAt mem ret = tape.words
  | _, _, _, _, _, _ => True

end PanZk.Zkvm.Samasika.Book
