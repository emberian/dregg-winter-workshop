-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3S03Graph

/-!
# The ExitP withdrawal graph

ExitP proves 2^14 word gates `a & b = c` over a table of 2^14 words. It
withdraws one vault note in full: a real input with its depth-16 path to the
public root, and a zero-value dummy input under the same key whose note salt
is private, with the nullifiers of both. This file is the source of those
gates, written from the relation:

* `lane p r j` is lane `j` of Keccak state `r` of port `p`. Ports `0 ..< 16`
  hash the path nodes, `16` and `17` the two blocks of the real note, `18` the
  key's public half (`pkPrf5`), `19` the owner root, `20` and `21` the two
  nullifiers, and `22`, `23` the two blocks of the dummy note. Ports `18` to
  `21` run the last twelve Keccak rounds (one-block `TurboSHAKE256`), the
  others all twenty-four.
* `roundGates` are the chi rows of every round, each at the gate of its
  source lane.
* `ordinary k` are the 724 rows at gates `ordinaryAt ..< ordinaryAt + 724`:
  sixteen path levels of 32 rows (position bits, node framing, child
  selection, zero capacity), then the initial states of ports 18, 19, 16, 17,
  20 and 21, the twelve statement equalities, and the initial states of ports
  22 and 23. Each initial-state row places the words of a hash preimage in a
  padded rate block (`frame`).
* `k s` is the statement's projection `s` (`projections`). The emitted graph
  carries `marker + s` in its place, and `dreggference-p3` substitutes
  projection `s` of the request it proves or checks.

`json` writes `ExitP.json`, which `dreggference-p3` parses in `exit_plan.rs`
and `p3_private_exit.rs`, and the ExitP linker in `ExitP.lean` reads. Its
`ordinaryTape`, `ordinaryFields` and `extraKernel` entries (the EVM wiring
schedule) are compiled from this graph in `P3ExitTape`.

## Layout and the screen before release

`dreggference-p3` screens an ExitP packet before release with the S03 rank
screen (`p3_native_hiding`), run with one fold group. The graph's 2^14 words
are the logical table. The prover commits 2^15 words per share: the logical
words, then a half no gate reads, filled at random. The opening's claim point
is the wiring point with that extra word coordinate at 0, so the claim reads
the logical table alone. Two shares make 16 packed variables, and WHIR folds
6 then 4 and sends the last 6 (`p3_exit::pcs`; 27 queries on 18-bit and 18
on 18-bit indices, 105.4 bits). The screen splits after the first fold
group: 6 low variables (64-word blocks) and 10 high ones (1,024 positions: 9
word variables and the share).

* High side, every tape: the 512 share pairs and the 256 free blocks of the
  upper half are columns. Rows are the 192 binary coordinates of the
  switching tensor, 3 for the commitment's out-of-domain answer and at most
  27 first-tree query positions, so at most 222. The switching rows are zero
  off the 256 logical pairs, so the low side cannot be wider than 64 words:
  a first fold of 7 leaves 128 logical pairs for 192 rows (the run of
  4cb206b57 reached rank 128).
* The kernel vectors D need free blocks. Over the Cantor basis the high basis
  polynomial of share position `512 + g` is `X_g · W_9`, so a D supported on
  share pairs alone is `P · (1 + W_9)`: zero at domain positions 512 to 1023,
  opened or not, and the screen's root check refuses it on every tape. A first
  tree query in that range has a zero row on the pairs: that opened row is a
  function of the witness alone, which is the rank refusal. A free block `g`
  adds `X_g`, the product of `W_k` over the bits `k` of `g`, never zero on
  512..1023.
* The switching rows vanish on the upper half, so its 512 columns (upper pairs
  and free blocks) absorb the out-of-domain and query rows, and what is left on
  the 256 logical pairs is a binary system: the 192 switching rows and the
  binary coordinates of any query row at a position below 256. Each of the
  screen's 3 kernel vectors is `Σ c_m w_m` over 6 binary kernel vectors `w_m`
  of that system, with fixed generic coefficients and the upper columns solved
  from it (`p3_native_hiding::upper_kernel`). Its correction rows cost one cell
  sum per lane and binary part: at the payment test's withdrawal, 3 parts per
  vector reach 6,336 of the 7,488 wiring bits, 4 parts 6,912, and 6 parts all.
  The root check evaluates one combination of all 18 binary vectors with a
  generic value on every upper column. Until 2026-12-17 the vectors were the
  last free columns with an odd block (511, 509, 507), generic on about 222
  logical pairs; their rows cost one cell per lane and pair, 10.3 s of a 15.5 s
  Wasm proof.
* Low side: the 6-fold is 3 rows over K on each 64-word block, so each block
  needs 3 free words; the graph leaves at least 4.
* Wiring: 41 wire fields, 39 sent freely, 7,488 bits. One kernel vector D
  with shifts D ⊗ E, E zero on the first 4 lanes of each 64-word leaf and in
  the 6-fold kernel on the other 60 (rank 3), gives 57 × 64 = 3,648 bits, so
  the screen takes 3 kernel vectors (10,944 bits).

History. At (4, 3, 3) the screen could not pass on any tape: split after 7
folds it had 130 columns for at least 195 rows, and split at 6 the second
tree's rows needed two high rows each. At (6, 3) over 2^14 words per share
the graph fills every 64-word block, so no block is free: every tape failed
the root check (`BadRoot` on the sampled withdrawal at seed 198) and some
tapes the rank check first (`HighRank` on the payment test's withdrawal).
Leaving whole 64-word blocks free in this graph would move Keccak states out
of their cells; the larger committed table leaves the graph, its gates and
its proofs unchanged.
-/
namespace Dreggference.Evm.P3ExitGraph
set_option autoImplicit false
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabKeccak Dsig.Compiler.SlabGadgets
open PanZk.Pool.Pool5JoinSplitEvm PanZk.Pool.Pool5Spend
open PanZk.Keccak.Keccak256Slab

def wordCount := 16384
def maskAt := 15872
def maskWords := 260
def ordinaryAt := 15360
def marker : Nat := 0xeeee000000000000

/-! ## Keccak states -/

/-- One-block `TurboSHAKE256` ports run the last twelve rounds. -/
def short (p : Nat) : Bool := 18 ≤ p && p < 22

def roundsOf (p : Nat) : Nat := if short p then 12 else 24

/-- Round constant index of round `r` of port `p`. -/
def rcAt (p r : Nat) : BitVec 64 := rcF ((if short p then 12 else 0) + r)

/-- The 32-word cell of state `r` of port `p < 22`. -/
def state (p r : Nat) : Nat :=
  if p < 16 then (if r < 24 then 16 * r + p else 480 + p)
  else if r = roundsOf p then [508, 509, 506, 507, 510, 511].getD (p - 16) 0
  else 384 + 4 * (r + (if 20 ≤ p then 12 else 0)) + (if p < 18 then p - 16 else 2 + p % 2)

/-- The offset and the group of lane `j = x + 5 y` of a dummy state: lanes
with `x < 4` at offset `x` of group `y`, the five lanes with `x = 4` at
offset `y % 4` of groups 5 and 6. -/
def laneOff (j : Nat) : Nat := if j % 5 < 4 then j % 5 else j / 5 % 4
def laneGroup (j : Nat) : Nat := if j % 5 < 4 then j / 5 else 5 + j / 20

/-- Ports 22 and 23 use words 25 to 28 of cells 48 to 447, which the path
ports and ports 16 to 21 occupy, four lanes a cell: lane `j` of state `r` of
dummy port `p` is word `25 + laneOff j` of cell
`16 (r + 3) + 8 p + laneGroup j`. Its word bits are the offset (0 to 4), the
group (5 to 7), the port (8) and the row `r + 3` (9 to 13), the path ports'
round field, so the output state is row 27. Words 29 to 31 of every cell
stay free. -/
def sparse (p r j : Nat) : Nat :=
  32 * (16 * (r + 3) + 8 * p + laneGroup j) + 25 + laneOff j

def lane (p r j : Nat) : Nat := if p < 22 then 32 * state p r + j else sparse (p - 22) r j

/-- `rhoPiLimb` of the state whose lane `j` is word `src j`, as a linear form. -/
def bAt (src : Nat → Nat) (i : Nat) : SlabLin :=
  ⟨0#64, (bLin 0 i).terms.map fun t => (src t.1, t.2)⟩

/-- Chi row of lane `j` in round `r` of port `p`. -/
def roundRow (p r j : Nat) : SlabAndRow :=
  ⟨(bAt (lane p r) ((j + 1) % 5 + 5 * (j / 5))).not, bAt (lane p r) ((j + 2) % 5 + 5 * (j / 5)),
    ((SlabLin.word (lane p (r + 1) j)).xor (bAt (lane p r) j)).xor
      (SlabLin.const (if j = 0 then rcAt p r else 0#64))⟩

/-- Every round, port by port, in the order of the emitted `rounds`. -/
def roundList : List (Nat × Nat) :=
  ([18, 19, 16, 17] ++ List.range 16 ++ [20, 21, 22, 23]).flatMap fun p =>
    (List.range (roundsOf p)).map (p, ·)

def roundGates : List (Nat × SlabAndRow) :=
  roundList.flatMap fun x => (List.range 25).map fun j => (lane x.1 x.2 j, roundRow x.1 x.2 j)

/-! ## Rate blocks -/

/-- Terms of limb `j` from message words placed from byte `p`, each word the
XOR of the table words it lists. -/
def fieldTerms (j : Nat) : Nat → List (List Nat) → List (Nat × SlabShiftOp)
  | _, [] => []
  | p, m :: ms =>
    (if j = p / 8 then m.map (·, shlOp (8 * (p % 8))) else []) ++
      (if p % 8 ≠ 0 ∧ j = p / 8 + 1 then m.map (·, shrOp (64 - 8 * (p % 8))) else []) ++
      fieldTerms j (p + 8) ms

/-- Limb `j` of the padded blocks of `pfx ++ LE(lits)` with `domain`, the
table words `vars` XORed in word by word from byte `pfx.length`: message word
`t` is `lits[t] ^ XOR of the table words vars[t]` (`[]` where it is literal). -/
def frame (pfx : List UInt8) (lits : List (BitVec 64)) (vars : List (List Nat)) (domain : UInt8)
    (j : Nat) : SlabLin :=
  ⟨limbOfBytes (padAt (pfx ++ lits.flatMap le8) domain (k256Last (pfx.length + 8 * lits.length))) j,
    fieldTerms j pfx.length vars⟩

def words (at' n : Nat) : List (List Nat) := (List.range n).map fun i => [at' + i]

/-- Private key, guardian root, salt and dummy salt: cell 504 after the last
mask field (words 16128 to 16130), so no gate reads cell 505. -/
def keyAt := 16132
def guardAt := 16136
def saltAt := 16140
def dummySaltAt := 16143

/-- Lanes `0 ..< 4` of the last state of port `p`: its digest. -/
def digest (p : Nat) : List (List Nat) := (List.range 4).map fun i => [lane p (roundsOf p) i]

/-! ## Statement projections -/

/-- The 160 bytes whose words the ordinary rows take from the statement: the
withdrawn amount (low 16 bytes of `pubOut`) at byte 7, the scope at byte 31
followed by the nullifier domain byte, then root and both nullifiers. -/
def projBytes (pub : List (BitVec 64)) : List UInt8 :=
  List.replicate 7 0 ++ ((pub.drop 34).take 2).flatMap le8 ++ List.replicate 8 0 ++
    (pub.take 4).flatMap le8 ++ [31] ++ ((pub.drop 4).take 12).flatMap le8

def projections (pub : List (BitVec 64)) (s : Nat) : BitVec 64 :=
  limbOfBytes (byteAt (projBytes pub)) s

/-- The part of projection `s` that does not depend on the statement. -/
def projLit (s : Nat) : BitVec 64 := projections (List.replicate 44 0#64) s

/-! ## Ordinary rows -/

def zeroRow : SlabAndRow := ⟨SlabLin.zero, SlabLin.zero, SlabLin.zero⟩

/-- `w x = l` as a gate with an all-ones left side. -/
def eqRow (x : Nat) (l : SlabLin) : SlabAndRow :=
  ⟨SlabLin.const (BitVec.allOnes 64), SlabLin.word x, l⟩

/-- Word `x` is limb `l`, whose constant is projection `s` of the statement
when `slot = some s`. The rest of the limb's constant stays on the left. -/
def limbRow (k : Nat → BitVec 64) (x : Nat) (l : SlabLin) : Option Nat → SlabAndRow
  | none => eqRow x l
  | some s => ⟨SlabLin.const (BitVec.allOnes 64), ⟨l.constWord ^^^ projLit s, [(x, .id)]⟩,
      ⟨k s, l.terms⟩⟩

/-- The 25 rows fixing the first state of port `p`. -/
def absorb (k : Nat → BitVec 64) (p : Nat) (limb : Nat → SlabLin) (slot : Nat → Option Nat) :
    List SlabAndRow :=
  (List.range 25).map fun j => limbRow k (lane p 0 j) (limb j) (slot j)

/-- First block of a framed message, then zero capacity. -/
def firstBlock (f : Nat → SlabLin) (j : Nat) : SlabLin := if j < 17 then f j else SlabLin.zero

/-- Second block: the first block's output with the next 17 limbs XORed in. -/
def secondBlock (p : Nat) (f : Nat → SlabLin) (j : Nat) : SlabLin :=
  if j < 17 then ⟨(f (17 + j)).constWord, (lane p 24 j, .id) :: (f (17 + j)).terms⟩
  else SlabLin.word (lane p 24 j)

/-- Path level `l`: words 25 to 28 of the cells of states `l`, `16 + l` and
`32 + l` hold its two position bits with their products (`n < 4`) and its
eight selection products. Words 29 to 31 of those cells stay free, so every
32-word cell keeps three free words (see the layout section above). -/
def cellAt (l n : Nat) : Nat := 32 * (16 * (n / 4) + l) + 25 + n % 4

/-- Child word `j` of the 135-byte node message held in lanes `32 l ..< 32 l + 17`. -/
def child (l j : Nat) : List (Nat × SlabShiftOp) :=
  [(32 * l + j, .srl 56), (32 * l + j + 1, .sll 8)]

/-- The node below level `l`: the real note for level 0. -/
def below (l k : Nat) : Nat := if l = 0 then lane 17 24 k else lane (l - 1) 24 k

def lin (ts : List (Nat × SlabShiftOp)) : SlabLin := ⟨0#64, ts⟩

/-- The index word is the XOR of the 32 position-bit products. -/
def indexWord : List Nat := (List.range 16).flatMap fun l => [cellAt l 1, cellAt l 3]

def levelRows (l : Nat) : List SlabAndRow :=
  let m0 := cellAt l 0
  let m1 := cellAt l 2
  [eqRow m0 (SlabLin.shift m0 (.sar 63)), ⟨SlabLin.word m0, SlabLin.const (1#64 <<< (2 * l)),
      SlabLin.word (cellAt l 1)⟩,
    eqRow m1 (SlabLin.shift m1 (.sar 63)), ⟨SlabLin.word m1, SlabLin.const (1#64 <<< (2 * l + 1)),
      SlabLin.word (cellAt l 3)⟩,
    ⟨SlabLin.word (32 * l), SlabLin.const 0x00ffffffffffffff#64,
      SlabLin.const (limbOfBytes (byteAt drgqn5kTag) 0)⟩,
    ⟨SlabLin.word (32 * l + 16), SlabLin.const 0xff00000000000000#64,
      SlabLin.const 0x8100000000000000#64⟩] ++
  (List.range 4).flatMap (fun k =>
    let left := cellAt l (4 + 2 * k)
    let right := cellAt l (5 + 2 * k)
    [⟨SlabLin.word m0, lin (child l k ++ child l (k + 4)), SlabLin.word left⟩,
     ⟨SlabLin.word m0, lin (child l (k + 8) ++ child l (k + 12)), SlabLin.word right⟩,
     ⟨SlabLin.word m1, lin (child l k ++ [(left, .id)] ++ child l (k + 8) ++ [(right, .id)]),
       lin (child l k ++ [(left, .id)] ++ [(below l k, .id)])⟩]) ++
  (List.range' 17 8).map (fun j => eqRow (32 * l + j) SlabLin.zero) ++
  List.replicate 6 zeroRow

/-- `"DRGPN5K" || asset || amount || owner || appTag || salt`: the asset, the
amount and the app tag are zero in the frame (the amount is a projection),
the owner and the salt are table words. -/
def noteFrame (owner : List (List Nat)) (salt : Nat) : Nat → SlabLin :=
  frame drgpn5kTag (List.replicate 17 0#64) (List.replicate 6 [] ++ owner ++ List.replicate 4 [] ++
    words salt 3) 1

/-- `"DRGNF5\x01" || key || note || index || scope`: the scope is a projection. -/
def nullifierLits (index : BitVec 64) : List (BitVec 64) :=
  List.replicate 8 0#64 ++ [index] ++ List.replicate 4 0#64

def pkFrame : Nat → SlabLin := frame pk5Tag (List.replicate 4 0#64) (words keyAt 4) 31

def ownerFrame : Nat → SlabLin :=
  frame own5Tag (List.replicate 8 0#64) (digest 18 ++ words guardAt 4) 31

def realNote : Nat → SlabLin := noteFrame (digest 19) saltAt
def dummyNote : Nat → SlabLin := noteFrame (digest 19) dummySaltAt

def realNullifier : Nat → SlabLin :=
  frame nf5Tag (nullifierLits 0#64) (words keyAt 4 ++ digest 17 ++ [indexWord] ++ List.replicate 4 []) 31

/-- A dummy's index word has bit 63 set (`Pool5JoinSplitEvmInput::index_word`),
so its nullifier is that of no tree slot. -/
def dummyIndex : BitVec 64 := 1#64 <<< 63

def dummyNullifier : Nat → SlabLin :=
  frame nf5Tag (nullifierLits dummyIndex) (words keyAt 4 ++ digest 23 ++ List.replicate 5 []) 31

/-- The amount sits in limbs 4 to 6 of the real note, the scope in limbs 9 to
13 of each nullifier block. -/
def noteSlot (j : Nat) : Option Nat := if 4 ≤ j ∧ j < 7 then some (j - 4) else none
def scopeSlot (j : Nat) : Option Nat := if 9 ≤ j ∧ j < 14 then some (j - 6) else none

/-- Root and both nullifiers: projections 8 to 19. -/
def outRows (k : Nat → BitVec 64) : List SlabAndRow :=
  ([15, 20, 21].zipIdx.flatMap fun x =>
    (List.range 4).map fun i => eqRow (lane x.1 (roundsOf x.1) i) (SlabLin.const (k (8 + 4 * x.2 + i))))

def ordinary (k : Nat → BitVec 64) : List SlabAndRow :=
  (List.range 16).flatMap levelRows ++
  absorb k 18 (firstBlock pkFrame) (fun _ => none) ++
  absorb k 19 (firstBlock ownerFrame) (fun _ => none) ++
  absorb k 16 (firstBlock realNote) noteSlot ++
  absorb k 17 (secondBlock 16 realNote) (fun _ => none) ++
  absorb k 20 (firstBlock realNullifier) scopeSlot ++
  absorb k 21 (firstBlock dummyNullifier) scopeSlot ++
  outRows k ++
  absorb k 22 (firstBlock dummyNote) (fun _ => none) ++
  absorb k 23 (secondBlock 22 dummyNote) (fun _ => none)

/-! ## Where the statement enters the ordinary rows -/

/-- Row `r` with the constant of its c side set to projection `s`. -/
def withProj (k : Nat → BitVec 64) (r : SlabAndRow) : Option Nat → SlabAndRow
  | none => r
  | some s => ⟨r.a, r.b, ⟨k s, r.c.terms⟩⟩

def absorbSlots (slot : Nat → Option Nat) : List (Option Nat) := (List.range 25).map slot

def outSlots : List (Option Nat) :=
  [15, 20, 21].zipIdx.flatMap fun x => (List.range 4).map fun i => some (8 + 4 * x.2 + i)

/-- The projection the c side of each row of `ordinary` carries, row by row:
`slot j` for limb `j` of an absorbed block, `8 + 4 x + i` for the output
rows, `none` for the rest. -/
def projSlots : List (Option Nat) :=
  ((List.range 16).flatMap levelRows).map (fun _ => none) ++
  absorbSlots (fun _ => none) ++ absorbSlots (fun _ => none) ++ absorbSlots noteSlot ++
  absorbSlots (fun _ => none) ++ absorbSlots scopeSlot ++ absorbSlots scopeSlot ++ outSlots ++
  absorbSlots (fun _ => none) ++ absorbSlots (fun _ => none)

theorem zipWith_none (k : Nat → BitVec 64) :
    ∀ l : List SlabAndRow, List.zipWith (withProj k) l (l.map fun _ => none) = l
  | [] => rfl
  | r :: rs => by rw [List.map_cons, List.zipWith_cons_cons, zipWith_none k rs]; rfl

theorem absorb_proj (k : Nat → BitVec 64) (p : Nat) (f : Nat → SlabLin) (slot : Nat → Option Nat) :
    List.zipWith (withProj k) (absorb (fun _ => 0#64) p f slot) (absorbSlots slot) = absorb k p f slot := by
  unfold absorb absorbSlots
  rw [List.zipWith_map, List.zipWith_self]
  apply List.map_congr_left
  intro j _
  generalize slot j = s
  cases s <;> rfl

theorem outRows_proj (k : Nat → BitVec 64) :
    List.zipWith (withProj k) (outRows fun _ => 0#64) outSlots = outRows k := rfl

theorem length_absorb (k : Nat → BitVec 64) (p : Nat) (f : Nat → SlabLin) (slot : Nat → Option Nat) :
    (absorb k p f slot).length = 25 := by simp [absorb]

theorem length_absorbSlots (slot : Nat → Option Nat) : (absorbSlots slot).length = 25 := by
  simp [absorbSlots]

theorem length_outRows (k : Nat → BitVec 64) : (outRows k).length = 12 := rfl
theorem length_outSlots : outSlots.length = 12 := rfl

theorem length_levelRows (l : Nat) : (levelRows l).length = 32 := rfl

/-- **The statement enters `ordinary` only through the c constants that
`projSlots` names**: `ordinary k` is `ordinary` of the zero statement with
the c constant of each row that carries projection `s` set to `k s`. -/
theorem ordinary_proj (k : Nat → BitVec 64) :
    ordinary k = List.zipWith (withProj k) (ordinary fun _ => 0#64) projSlots := by
  unfold ordinary projSlots
  simp only [List.zipWith_append, List.length_append, List.length_map, length_absorb,
    length_absorbSlots, length_outRows, length_outSlots, absorb_proj, outRows_proj, zipWith_none]

theorem length_ordinary (k : Nat → BitVec 64) : (ordinary k).length = 724 := by
  unfold ordinary
  simp only [List.length_append, length_absorb, length_outRows, List.length_flatMap, length_levelRows]
  rfl

/-- Each nonzero gate with its index. All other gates are `0 & 0 = 0`. -/
def gates (k : Nat → BitVec 64) : List (Nat × SlabAndRow) :=
  roundGates ++ (ordinary k).zipIdx.map fun r => (ordinaryAt + r.2, r.1)

/-- The ExitP relation on a table for a 44-word statement. -/
def Sat (pub : List (BitVec 64)) (table : Nat → BitVec 64) : Prop :=
  pub.length = 44 ∧ ∀ g ∈ gates (projections pub), g.2.Sat table

/-! ## The emitted file -/

/-- The graph `dreggference-p3` and the linker read: projection `s` is the
constant `marker + s`. -/
def emitted : Nat → BitVec 64 := fun s => BitVec.ofNat 64 (marker + s)

def joinMap {α : Type} (f : α → String) (xs : List α) : String := ",".intercalate (xs.map f)

def sideJson (l : SlabLin) : String :=
  "[" ++ toString l.constWord.toNat ++ ",[" ++ joinMap (fun t : Nat × SlabShiftOp =>
    "[" ++ toString t.1 ++ "," ++ toString t.2.toPair.1.toNat ++ "," ++
      toString t.2.toPair.2.toNat ++ "]") l.terms ++ "]]"

def rowJson (r : SlabAndRow) : String :=
  "[" ++ sideJson r.a ++ "," ++ sideJson r.b ++ "," ++ sideJson r.c ++ "]"

def roundJson (x : Nat × Nat) : String :=
  "[[" ++ joinMap (fun j => toString (lane x.1 x.2 j)) (List.range 25) ++ "],[" ++
    joinMap (fun j => toString (lane x.1 (x.2 + 1) j)) (List.range 25) ++ "]," ++
    toString (rcAt x.1 x.2).toNat ++ "]"

/-- Everything but the EVM wiring schedule. -/
def graphJson : String :=
  "{\"format\":\"Pool5/S03/private-dummy/528/experiment1\",\"words\":" ++ toString wordCount ++
    ",\"maskAt\":" ++ toString maskAt ++ ",\"maskWords\":" ++ toString maskWords ++
    ",\"ordinaryAt\":" ++ toString ordinaryAt ++ ",\"publicMarker\":" ++ toString marker ++
    ",\"ordinary\":[" ++ joinMap rowJson (ordinary emitted) ++
    "],\"rho\":[" ++ joinMap (fun l => toString (rhoOff l)) (List.range 25) ++
    "],\"rounds\":[" ++ joinMap roundJson roundList ++ "]"

/-- `ExitP.json`: the graph, then the entries of `schedule`, a JSON object. -/
def json (schedule : String) : String :=
  graphJson ++ "," ++ String.ofList ((schedule.toList.reverse.dropWhile Char.isWhitespace).reverse.drop 1)

/-- Strictly increasing after sorting: no two gates share an index. -/
def distinct (xs : List Nat) : Bool :=
  let a := xs.toArray.qsort (· < ·)
  (List.range (a.size - 1)).all fun i => a[i]! < a[i + 1]!

/-- Everything the fixed-width fields, the gate ranges and the Rust reader
rely on: 528 rounds and 724 rows, distinct gates below 2^14, terms that
read table words outside the masks, fewer than 256 terms a side, and no
constant of the graph that the reader would take for a projection. -/
def fits : Bool :=
  let o := ordinary emitted
  let literal := (ordinary fun _ => 0#64).flatMap fun r => [r.a, r.b, r.c]
  let all := (gates emitted).flatMap fun g => [g.2.a, g.2.b, g.2.c]
  roundList.length == 528 && o.length == 724 &&
    distinct ((gates emitted).map (·.1)) &&
    (gates emitted).all (fun g => g.1 < wordCount) &&
    all.all (fun l => l.terms.length < 256 && l.terms.all fun t =>
      t.1 < maskAt || (maskAt + maskWords ≤ t.1 && t.1 < wordCount)) &&
    literal.all (fun l => l.constWord.toNat < marker || marker + 20 ≤ l.constWord.toNat)

end Dreggference.Evm.P3ExitGraph
