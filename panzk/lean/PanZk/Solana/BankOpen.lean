import PanZk.Solana.TreeSlab

/-!
# One Solana bank whose images are hashed by BLAKE3 tree openings

`BankStep.stepCircuit` hashes every changed image whole. `stepCircuit` here hashes every side of
a change by a tree opening (`TreeSlab.sideRows`): a change whose two images have one length is a
pair opening of the chunks it names (`Change.opened`, typically the chunks that differ) and the
chunks of the address, sharing the chaining values of every other subtree between its two sides;
any other side is opened whole. A 131 KB image changed in a few bytes is then hashed in a few
chunks, the parents above them and the root, on each side, instead of twice whole.

The rows

* add the lattice hash of every new side's output and subtract that of every old side's from the
  parent's lattice vector (`TreeSlab.sideRows`);
* read the address bytes from the open chunks of each side into the change's address words, and
  check that addresses increase strictly from change to change (`BankStep.ltRows`);
* for a pair, check that the two root outputs differ at the root output word `Change.diff`;
* hash the result into Agave's bank hash (`BankSlab.bankRows`).

`stepCircuit_sound` states what every satisfying trace holds, in terms of the openings it holds
(`sideTree`): each has the image's shape, its last chunk open, an output, and the change's address
as its last 32 bytes (`SideOk`); a pair's openings share every closed chaining value and have
different outputs (`ChangeOk`). Liveness of the images is not checked here: what binds the
openings to the chain's images is `Solana.Root`, which compares a chain of
such steps with the chain of the images themselves (`Solana.OpenStep` makes a satisfying trace a
`Solana.Root.Step`).

## Old sides read from earlier banks

A change may instead READ its old side (`Change.read`): the step holds the old image's root output
words and its 256 lattice words as committed words (`readOut`, `readLat`) and subtracts those
lattice words from the vector as an opened side's are, with no opening, no address rows and no
compressions for that side. What binds those words is not this circuit but an earlier bank's
opening of the same record: the step of the next slot holds a copy of this slot's after records
(`recordWords` each; `stepCircuit`'s `prev` words) and its read sides are found among them, and
`Solana.Root.Shape` needs only that each record is bound by SOME opening. A read side of a pair
keeps the new side's opening as it is (the same chunks, the same closed chaining values, now read
by the new side alone), and the pair's two root outputs still differ at `Change.diff`. A shape
with no read side is laid out word for word as before; `stepCircuit_sound` states what a trace
holds for such shapes (`Change.WF.noRead`).
-/

namespace PanZk.Solana.BankOpen

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Passkey.Sha256Slab (u wd andRow_eq)
open PanZk.Solana.LatticeSlab
open PanZk.Solana.TreeSlab
open PanZk.Solana.Blake3 (Output Tree chunks chunkSize)
open PanZk.Solana.BankStep (Bytes imgByte byteRow byteRow_sound ltRows ltRows_sound D lex_of_D_lt
  Increasing maxImage shl32_eq parentAccA changesBase laneRaw cbase)
open PanZk.Solana.LatticePack (laneOf_lt coordOf accWord PInstSat)
open Dsig.Compiler.SlabArx (SlabArxCircuit)
open PanZk.Solana.Blake3Arx (InstSat)

set_option autoImplicit false

/-! ## The table's shape -/

/-- One row of the change table: the image length on each side (`none`: absent), and for two
images of one length the chunks its pair opening opens besides the address's, and a root output
word (`0 .. 23`: chaining value, then message block) where the two root outputs differ. -/
structure Change where
  old : Option Nat
  new : Option Nat
  opened : List Nat
  diff : Nat
  /-- The old side is read from an earlier bank's after records instead of opened. -/
  read : Bool := false
  deriving Repr, DecidableEq

/-- Both images present, of one length: a pair opening. -/
def Change.paired (c : Change) : Bool :=
  match c.old, c.new with
  | some l, some l' => l == l'
  | _, _ => false

/-- The chunks holding the last 32 bytes of an image of `len` bytes. -/
def keyChunks (len : Nat) : List Nat := [(len - 32) / 1024, (len - 1) / 1024]

/-- The chunks a side opens: a pair's `opened` and its address's; any other side every chunk. -/
def Change.isOpen (c : Change) (len j : Nat) : Bool :=
  !c.paired || c.opened.contains j || (keyChunks len).contains j

def Change.skel (c : Change) (len : Nat) : Skel := Skel.of (c.isOpen len) (chunks len) 0

structure Change.WF (c : Change) : Prop where
  present : c.old ≠ none ∨ c.new ≠ none
  old : ∀ l, c.old = some l → 73 ≤ l ∧ l ≤ maxImage
  new : ∀ l, c.new = some l → 73 ≤ l ∧ l ≤ maxImage
  diff : c.diff < 24
  /-- `stepCircuit_sound` speaks of opened sides; a read side's record is bound by an earlier
  step's opening (module docs). -/
  noRead : c.read = false

/-- A change placed from word `b`: the closed chaining values of a pair from `cvb`, each present
side's length and base, the address words `sb .. sb + 31`, a pair's difference carry `db`, the
borrow chain to the next change's address `ob ..`, and the first word after the change. -/
structure Placed where
  change : Change
  cvb : Nat
  old : Option (Nat × Nat)
  /-- A read old side's first word (`readOut`). -/
  read : Option Nat
  new : Option (Nat × Nat)
  sb : Nat
  db : Nat
  ob : Nat
  next : Nat

/-- The closed subtrees of a skeleton. -/
def cvCount : Skel → Nat
  | .chunk => 0
  | .join l r => cvCount l + cvCount r
  | .closed => 1

def Placed.skel (p : Placed) (l : Nat) : Skel := p.change.skel l

/-- The first word after a side placed at `b`. -/
def sideEndAt (c : Change) (cvb : Nat) : Option Nat → Nat → Nat
  | none, b => b
  | some l, b => sideEnd l (c.skel l) b

/-- A read old side from word `n`: its 24 root output words (`outVal`'s order), its 256 lattice
words (four coordinates a word), then the accumulation of `LatticePack.laneBlock`. -/
def readOut (n : Nat) : Nat := n
def readLat (n : Nat) : Nat := n + 24
def readAcc (n : Nat) : Nat := n + 280
def readEnd (n : Nat) : Nat := n + 1048

/-- The words of one after record a later step reads its old sides from: the 32 address bytes a
word each, the image length, the 24 root output words and the 256 lattice words. -/
def recordWords : Nat := 32 + 1 + 24 + 256

def placeOne (c : Change) (more : Bool) (b : Nat) : Placed :=
  let bo := b + 8 * (match c.old with | some l => cvCount (c.skel l) | none => 0)
  let nb := if c.read then readEnd bo else sideEndAt c b c.old bo
  let sb := sideEndAt c b c.new nb
  let db := sb + 32
  let ob := db + (if c.paired then 1 else 0)
  ⟨c, b, if c.read then none else c.old.map (·, bo), if c.read then some bo else none,
    c.new.map (·, nb), sb, db, ob, ob + (if more then 32 else 0)⟩

def place : List Change → Nat → List Placed
  | [], _ => []
  | c :: cs, b => placeOne c (!cs.isEmpty) b :: place cs (placeOne c (!cs.isEmpty) b).next

def placeEnd : List Change → Nat → Nat
  | [], b => b
  | c :: cs, b => placeEnd cs (placeOne c (!cs.isEmpty) b).next

/-! ## Rows of one change -/

/-- A side's lattice term from the accumulator `acc`, and the accumulator after it. -/
def termAt (p : Placed) (add : Bool) (acc : Nat × Nat) :
    Option (Nat × Nat) → List SlabAndRow × (Nat × Nat)
  | none => ([], acc)
  | some (l, b) => (sideRows l (p.skel l) cbase p.cvb add acc b, sideSumAcc l (p.skel l) b)

/-- The old side's term: its opening's, or a read side's lattice words subtracted as one block. -/
def oldAt (p : Placed) (acc : Nat × Nat) : List SlabAndRow × (Nat × Nat) :=
  match p.read with
  | some n => ((LatticePack.laneBlock false acc (readLat n) (readAcc n)).unrollAnd,
      LatticePack.laneSumAcc (readAcc n))
  | none => termAt p false acc p.old

def termInstsAt (p : Placed) : Option (Nat × Nat) → List (List Nat × List Nat)
  | none => []
  | some (l, b) => sideInsts l (p.skel l) cbase p.cvb b

def termRootAt : Option (Nat × Nat) → List (List Nat × List Nat)
  | none => []
  | some (_, b) => sideRootInsts cbase b

/-- The opening a side lays out. -/
def Placed.side (p : Placed) (l b : Nat) : Res := sideOf l (p.skel l) cbase p.cvb b

/-- The address words hold the side's last 32 bytes, read from its open chunks. -/
def keyRows (p : Placed) : Option (Nat × Nat) → List SlabAndRow
  | none => []
  | some (l, b) => (List.range 32).map fun i =>
      byteRow (chunkBase (p.side l b).chunks ((l - 32 + i) / 1024)) ((l - 32 + i) % 1024) (p.sb + i)

/-- Root output word `d` of a side: chaining value word `d < 8`, else message word `d - 8`. -/
def outWord (o : OutLoc) (d : Nat) : Nat :=
  if h : d < 8 then o.cv ⟨d, h⟩ else if h' : d - 8 < 16 then o.msg ⟨d - 8, h'⟩ else 0

/-- Root output word `d` of an output. -/
def outVal (o : Output) (d : Nat) : UInt32 :=
  if h : d < 8 then o.cv[d] else if h' : d - 8 < 16 then o.block[d - 8] else 0

/-- The 32-bit words `x` and `y` differ: the carry chain `c` of `x << 32 ⊕ y << 32` plus all ones
carries out of bit 63. -/
def neRows (x y c : Nat) : List SlabAndRow :=
  [carryRow ((SlabLin.shift x (.sll 32)).xor (SlabLin.shift y (.sll 32)))
      (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c,
   SlabAndRow.eqLin (sr63 c) (SlabLin.const 1#64)]

/-- A pair's two root outputs differ at word `diff` (a read old side's committed word). -/
def diffRows (p : Placed) : List SlabAndRow :=
  match p.read with
  | some n => match p.new with
    | some (l', b') =>
      if p.change.paired then
        neRows (readOut n + p.change.diff) (outWord (p.side l' b').loc.outLoc p.change.diff) p.db
      else []
    | none => []
  | none =>
    match p.old, p.new with
    | some (l, b), some (l', b') =>
      if p.change.paired then
        neRows (outWord (p.side l b).loc.outLoc p.change.diff) (outWord (p.side l' b').loc.outLoc p.change.diff) p.db
      else []
    | _, _ => []

/-- The address of `p` is below the address of `q`. -/
def orderRows (p q : Placed) : List SlabAndRow :=
  ltRows ((List.range 32).map fun i => (wd (p.sb + i), wd (q.sb + i))) p.ob ++
    [SlabAndRow.eqLin (sr63 p.ob) (SlabLin.const 1#64)]

def changeRows (acc : Nat × Nat) (p : Placed) : List SlabAndRow × (Nat × Nat) :=
  let o := oldAt p acc
  let n := termAt p true o.2 p.new
  (o.1 ++ n.1 ++ keyRows p p.old ++ keyRows p p.new ++ diffRows p, n.2)

def stepRows : List Placed → Nat × Nat → List SlabAndRow × (Nat × Nat)
  | [], acc => ([], acc)
  | p :: ps, acc =>
    let c := changeRows acc p
    let r := stepRows ps c.2
    (c.1 ++ (match ps with | [] => [] | q :: _ => orderRows p q) ++ r.1, r.2)

def stepInsts (ps : List Placed) : List (List Nat × List Nat) :=
  ps.flatMap fun p => termInstsAt p p.old ++ termInstsAt p p.new

def stepRootInsts (ps : List Placed) : List (List Nat × List Nat) :=
  ps.flatMap fun p => termRootAt p.old ++ termRootAt p.new

/-! ### The same rows as fixed rows and uniform row blocks -/

def termAtFixed (p : Placed) : Option (Nat × Nat) → List SlabAndRow
  | none => []
  | some (l, b) => sideFixed l (p.skel l) cbase p.cvb b

def termAtBlocks (p : Placed) (add : Bool) (acc : Nat × Nat) : Option (Nat × Nat) → List UniformRowBlock
  | none => []
  | some (l, b) => [sideBlock l (p.skel l) add acc b]

def changeFixed (p : Placed) : List SlabAndRow :=
  termAtFixed p p.old ++ termAtFixed p p.new ++ keyRows p p.old ++ keyRows p p.new ++ diffRows p

def oldBlocks (p : Placed) (acc : Nat × Nat) : List UniformRowBlock :=
  match p.read with
  | some n => [LatticePack.laneBlock false acc (readLat n) (readAcc n)]
  | none => termAtBlocks p false acc p.old

def changeBlocks (acc : Nat × Nat) (p : Placed) : List UniformRowBlock :=
  oldBlocks p acc ++ termAtBlocks p true (oldAt p acc).2 p.new

def stepFixed : List Placed → Nat × Nat → List SlabAndRow
  | [], _ => []
  | p :: ps, acc =>
    changeFixed p ++ (match ps with | [] => [] | q :: _ => orderRows p q) ++
      stepFixed ps (changeRows acc p).2

def stepBlocks : List Placed → Nat × Nat → List UniformRowBlock
  | [], _ => []
  | p :: ps, acc => changeBlocks acc p ++ stepBlocks ps (changeRows acc p).2

theorem termAt_cov (p : Placed) (add : Bool) (acc : Nat × Nat) (x : Option (Nat × Nat)) :
    ∀ r ∈ (termAt p add acc x).1, Cov (termAtFixed p x) (termAtBlocks p add acc x) r := by
  intro r hr
  match x with
  | none => simp [termAt] at hr
  | some (l, b) =>
    rcases List.mem_append.1 hr with hr | hr
    · exact .inl hr
    · exact .inr ⟨_, List.mem_singleton_self _, hr⟩

theorem oldAt_cov (p : Placed) (acc : Nat × Nat) :
    ∀ r ∈ (oldAt p acc).1, Cov (termAtFixed p p.old) (oldBlocks p acc) r := by
  intro r hr
  cases e : p.read with
  | none =>
    simp only [oldAt, oldBlocks, e] at hr ⊢
    exact termAt_cov p false acc p.old r hr
  | some n =>
    simp only [oldAt, oldBlocks, e] at hr ⊢
    exact .inr ⟨_, List.mem_singleton_self _, hr⟩

theorem changeRows_cov (acc : Nat × Nat) (p : Placed) :
    ∀ r ∈ (changeRows acc p).1, Cov (changeFixed p) (changeBlocks acc p) r := by
  intro r hr
  simp only [changeRows, List.mem_append] at hr
  rcases hr with (((h | h) | h) | h) | h
  · exact (oldAt_cov _ _ r h).mono (fun x hx => by simp [changeFixed, hx])
      (fun b hb => by simp [changeBlocks, hb])
  · exact (termAt_cov _ _ _ _ r h).mono (fun x hx => by simp [changeFixed, hx])
      (fun b hb => by simp [changeBlocks, hb])
  all_goals exact .inl (by simp [changeFixed, h])

theorem stepRows_cov : ∀ (ps : List Placed) (acc : Nat × Nat),
    ∀ r ∈ (stepRows ps acc).1, Cov (stepFixed ps acc) (stepBlocks ps acc) r
  | [], _, r, hr => by simp [stepRows] at hr
  | p :: ps, acc, r, hr => by
    simp only [stepRows, List.mem_append] at hr
    rcases hr with (h | h) | h
    · exact (changeRows_cov acc p r h).mono (fun x hx => by simp [stepFixed, hx])
        (fun b hb => by simp [stepBlocks, hb])
    · exact .inl (by simp only [stepFixed, List.mem_append]; exact .inl (.inr h))
    · exact (stepRows_cov ps _ r h).mono (fun x hx => by simp [stepFixed, hx])
        (fun b hb => by simp [stepBlocks, hb])

/-! ## What the rows of one change say -/

/-- The address bytes the change's words hold. -/
def keyWords (w : Nat → BitVec 64) (p : Placed) : Bytes :=
  (List.range 32).map fun i => UInt8.ofNat (w (p.sb + i)).toNat

/-- A side's length and the opening the trace holds. -/
def sideTree (w : Nat → BitVec 64) (p : Placed) : Option (Nat × Nat) → Option (Nat × Tree)
  | none => none
  | some (l, b) => some (l, (p.side l b).tree w)

def Placed.oldSide (w : Nat → BitVec 64) (p : Placed) : Option (Nat × Tree) := sideTree w p p.old
def Placed.newSide (w : Nat → BitVec 64) (p : Placed) : Option (Nat × Tree) := sideTree w p p.new

/-- An opening as a step holds it: the shape of an image of `l` bytes, its last chunk open, an
output, the change's address as its last 32 bytes. -/
structure SideOk (w : Nat → BitVec 64) (p : Placed) (l : Nat) (t : Tree) : Prop where
  fits : t.Fits l (chunks l) 0
  spine : t.Spine
  out : ∃ o, t.out (chunks l) 0 = some o
  key : ∀ i, i < 32 → t.byteAt (chunks l) 0 (l - 32 + i) = (keyWords w p)[i]?
  len : 73 ≤ l ∧ l ≤ maxImage

structure ChangeOk (w : Nat → BitVec 64) (p : Placed) : Prop where
  present : p.oldSide w ≠ none ∨ p.newSide w ≠ none
  old : ∀ l t, p.oldSide w = some (l, t) → SideOk w p l t
  new : ∀ l t, p.newSide w = some (l, t) → SideOk w p l t
  pair : ∀ l t t', p.oldSide w = some (l, t) → p.newSide w = some (l, t') → Tree.Pair t t'
  differ : ∀ l t t', p.oldSide w = some (l, t) → p.newSide w = some (l, t') →
    t.out (chunks l) 0 ≠ t'.out (chunks l) 0
  bytes : ∀ i, i < 32 → (w (p.sb + i)).toNat < 256

/-- Lattice coordinate `i` of a side's output, `0` for an absent side. -/
def latOpt (x : Option (Nat × Tree)) (i : Fin 1024) : Int :=
  match x with
  | none => 0
  | some (l, t) => match t.out (chunks l) 0 with
    | some o => (o.lat i).val
    | none => 0

theorem chunks_le (l : Nat) (h : l ≤ maxImage) : chunks l ≤ 2 ^ 32 := by
  unfold chunks maxImage at *; split <;> omega

theorem skel_fits (c : Change) (l : Nat) : (c.skel l).Fits (chunks l) :=
  Skel.of_fits _ _ _ (by unfold chunks; split <;> omega)

theorem last_open (c : Change) (l : Nat) (hl : 73 ≤ l) : c.isOpen l (chunks l - 1) = true := by
  have : chunks l - 1 = (l - 1) / 1024 := by unfold chunks; split <;> omega
  simp [Change.isOpen, keyChunks, this]

theorem skel_spine (c : Change) (l : Nat) (hl : 73 ≤ l) : (c.skel l).Spine :=
  Skel.of_spine _ _ _ (by unfold chunks; split <;> omega) (by simpa using last_open c l hl)

theorem skel_root (c : Change) (l : Nat) (hl : 73 ≤ l) : c.skel l ≠ .closed :=
  Skel.of_root _ _ (by unfold chunks; split <;> omega) (last_open c l hl)

theorem key_open (c : Change) (l i : Nat) (hi : i < 32) : c.isOpen l ((l - 32 + i) / 1024) = true := by
  have : (l - 32 + i) / 1024 = (l - 32) / 1024 ∨ (l - 32 + i) / 1024 = (l - 1) / 1024 := by omega
  rcases this with e | e <;> simp [Change.isOpen, keyChunks, e]

/-- **One side.** Its lattice term moves the accumulator by its opening's output, and the opening
is as `SideOk` says. -/
theorem side_sound (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (p : Placed) (l b : Nat)
    (hl : 73 ≤ l ∧ l ≤ maxImage)
    (add : Bool) (acc : Nat × Nat)
    (h : ∀ r ∈ (termAt p add acc (some (l, b))).1, r.Sat w)
    (hk : ∀ r ∈ keyRows p (some (l, b)), r.Sat w)
    (hb : ∀ y ∈ termInstsAt p (some (l, b)), InstSat w y) (hp : ∀ y ∈ termRootAt (some (l, b)), PInstSat w y) :
    SideOk w p l ((p.side l b).tree w) ∧
    ∀ i : Fin 1024, (coordOf w (termAt p add acc (some (l, b))).2 i.val : Int) =
      ((coordOf w acc i.val : Int) + (if add then 1 else -1) * latOpt (some (l, (p.side l b).tree w)) i)
        % 65536 := by
  have s := sideRows_sound l (p.skel l) cbase p.cvb (by omega) (chunks_le l hl.2) (skel_fits _ l)
    (skel_root _ l hl.1) add acc b w hcb h hb hp
  obtain ⟨fits, o, ho, _, lat⟩ := s
  refine ⟨⟨fits, side_spine w _ _ _ _ _ (skel_spine _ l hl.1), ⟨o, ho⟩, fun i hi => ?_, hl⟩, fun i => ?_⟩
  · have m := chunkBase_mem (side_has l (p.change.isOpen l) cbase p.cvb b
      ((l - 32 + i) / 1024) (by unfold chunks; split <;> omega) (key_open _ l i hi))
    have e := side_byte w l (p.skel l) cbase p.cvb b (l - 32 + i) (skel_fits _ l) (by omega) m
    have row := byteRow_sound (hk _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
    simp only [Placed.side, Placed.skel, Change.skel] at e ⊢
    rw [e, keyWords, List.getElem?_map, List.getElem?_range hi, Option.map_some, row]
    rfl
  · have := lat i
    simp only [latOpt, Placed.side, ho, termAt]
    exact this

theorem outWord_val (w : Nat → BitVec 64) (ol : OutLoc) (o : Output) (inv : OutInv w ol o) (d : Nat)
    (hd : d < 24) : u (w (outWord ol d)) = outVal o d := by
  unfold outWord outVal
  by_cases lo : d < 8
  · simp only [lo, ↓reduceDIte]; exact inv.cv ⟨d, lo⟩
  · simp only [lo, ↓reduceDIte, show d - 8 < 16 by omega]; exact inv.msg ⟨d - 8, by omega⟩

theorem differ_of (w : Nat → BitVec 64) (x y c : Nat)
    (h : ∀ r ∈ neRows x y c, r.Sat w) : u (w x) ≠ u (w y) := by
  intro same
  simp only [neRows, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  have cr := (carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) h.1).1
  have t := (eqLin_sat_iff w _ _).1 h.2
  rw [eval_sr63, eval_const] at t
  have z := shl32_eq same
  rw [t, eval_xor, eval_shift, eval_shift, eval_sll _ _ (by decide), eval_sll _ _ (by decide)] at cr
  simp only [show (32 : UInt8).toNat = 32 from rfl] at cr
  rw [z, BitVec.xor_self, eval_const, eval_zero] at cr
  simp at cr

theorem termAt_sound (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (p : Placed) (add : Bool) (acc : Nat × Nat)
    (x : Option (Nat × Nat)) (hx : ∀ l b, x = some (l, b) → 73 ≤ l ∧ l ≤ maxImage)
    (h : ∀ r ∈ (termAt p add acc x).1, r.Sat w) (hk : ∀ r ∈ keyRows p x, r.Sat w)
    (hb : ∀ y ∈ termInstsAt p x, InstSat w y) (hp : ∀ y ∈ termRootAt x, PInstSat w y) :
    (∀ l t, sideTree w p x = some (l, t) → SideOk w p l t) ∧
    ∀ i : Fin 1024, (coordOf w (termAt p add acc x).2 i.val : Int) =
      ((coordOf w acc i.val : Int) + (if add then 1 else -1) * latOpt (sideTree w p x) i) % 65536 := by
  match x, hx, h, hk, hb, hp with
  | none, _, _, _, _, _ =>
    refine ⟨fun l t e => by simp [sideTree] at e, fun i => ?_⟩
    simp only [termAt, sideTree, latOpt]
    have := laneOf_lt (w (accWord acc (i.val / 4))) (i.val % 4)
    simp only [coordOf]; omega
  | some (l, b), hx, h, hk, hb, hp =>
    have s := side_sound w hcb p l b (hx l b rfl) add acc h hk hb hp
    refine ⟨fun l' t e => ?_, s.2⟩
    simp only [sideTree, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact s.1

/-- A side's root output words carry its opening's output. -/
theorem side_root (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (p : Placed) (l b : Nat)
    (hl : 73 ≤ l ∧ l ≤ maxImage)
    (add : Bool) (acc : Nat × Nat) (h : ∀ r ∈ (termAt p add acc (some (l, b))).1, r.Sat w)
    (hb : ∀ y ∈ termInstsAt p (some (l, b)), InstSat w y) (hp : ∀ y ∈ termRootAt (some (l, b)), PInstSat w y) :
    ∃ o, ((p.side l b).tree w).out (chunks l) 0 = some o ∧ OutInv w (p.side l b).loc.outLoc o := by
  obtain ⟨_, o, ho, inv, _⟩ := sideRows_sound l (p.skel l) cbase p.cvb (by omega) (chunks_le l hl.2)
    (skel_fits _ l) (skel_root _ l hl.1) add acc b w hcb h hb hp
  exact ⟨o, ho, inv⟩

theorem keyRows_bytes (w : Nat → BitVec 64) (p : Placed) (l b : Nat)
    (hk : ∀ r ∈ keyRows p (some (l, b)), r.Sat w) : ∀ i, i < 32 → (w (p.sb + i)).toNat < 256 := by
  intro i hi
  rw [byteRow_sound (hk _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)), imgByte]
  exact Nat.mod_lt _ (by decide)

theorem changeRows_sound (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) (c : Change)
    (hc : c.WF) (more : Bool) (b : Nat)
    (acc : Nat × Nat) (h : ∀ r ∈ (changeRows acc (placeOne c more b)).1, r.Sat w)
    (hb : ∀ y ∈ termInstsAt (placeOne c more b) (placeOne c more b).old ++
      termInstsAt (placeOne c more b) (placeOne c more b).new, InstSat w y)
    (hp : ∀ y ∈ termRootAt (placeOne c more b).old ++ termRootAt (placeOne c more b).new, PInstSat w y) :
    ChangeOk w (placeOne c more b) ∧
    ∀ i : Fin 1024, (coordOf w (changeRows acc (placeOne c more b)).2 i.val : Int) =
      ((coordOf w acc i.val : Int) +
        (latOpt ((placeOne c more b).newSide w) i - latOpt ((placeOne c more b).oldSide w) i)) % 65536 := by
  let p := placeOne c more b
  have nr := hc.noRead
  have hr0 : p.read = none := by simp [p, placeOne, nr]
  have eo : oldAt p acc = termAt p false acc p.old := by simp only [oldAt, hr0]
  simp only [changeRows, List.mem_append] at h
  have ho : ∀ r ∈ (termAt p false acc p.old).1, r.Sat w := fun r hr =>
    h r (.inl (.inl (.inl (.inl (by rw [eo]; exact hr)))))
  have hn : ∀ r ∈ (termAt p true (termAt p false acc p.old).2 p.new).1, r.Sat w :=
    fun r hr => h r (.inl (.inl (.inl (.inr (by rw [eo]; exact hr)))))
  have hko : ∀ r ∈ keyRows p p.old, r.Sat w := fun r hr => h r (.inl (.inl (.inr hr)))
  have hkn : ∀ r ∈ keyRows p p.new, r.Sat w := fun r hr => h r (.inl (.inr hr))
  have hd : ∀ r ∈ diffRows p, r.Sat w := fun r hr => h r (.inr hr)
  have hbo : ∀ y ∈ termInstsAt p p.old, InstSat w y := fun y hy => hb y (List.mem_append_left _ hy)
  have hbn : ∀ y ∈ termInstsAt p p.new, InstSat w y := fun y hy => hb y (List.mem_append_right _ hy)
  have hpo : ∀ y ∈ termRootAt p.old, PInstSat w y := fun y hy => hp y (List.mem_append_left _ hy)
  have hpn : ∀ y ∈ termRootAt p.new, PInstSat w y := fun y hy => hp y (List.mem_append_right _ hy)
  have lo : ∀ l b', p.old = some (l, b') → 73 ≤ l ∧ l ≤ maxImage := by
    intro l b' e
    simp only [p, placeOne, nr, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at e
    obtain ⟨l', e', q⟩ := e
    cases q
    exact hc.old _ e'
  have ln : ∀ l b', p.new = some (l, b') → 73 ≤ l ∧ l ≤ maxImage := by
    intro l b' e
    simp only [p, placeOne, Option.map_eq_some_iff] at e
    obtain ⟨l', e', q⟩ := e
    cases q
    exact hc.new _ e'
  have so := termAt_sound w hcb p false acc p.old lo ho hko hbo hpo
  have sn := termAt_sound w hcb p true _ p.new ln hn hkn hbn hpn
  refine ⟨⟨?_, so.1, sn.1, ?_, ?_, ?_⟩, fun i => ?_⟩
  · rcases hc.present with o | n
    · left
      simp only [Placed.oldSide, placeOne, nr, Bool.false_eq_true, ↓reduceIte]
      cases e : c.old with
      | none => exact absurd e o
      | some l => simp [sideTree]
    · right
      simp only [Placed.newSide, placeOne]
      cases e : c.new with
      | none => exact absurd e n
      | some l => simp [sideTree]
  · intro l t t' eo en
    change sideTree w p p.old = some (l, t) at eo
    change sideTree w p p.new = some (l, t') at en
    match e1 : p.old, e2 : p.new, eo, en with
    | some (l1, b1), some (l2, b2), eo, en =>
      simp only [sideTree, Option.some.injEq, Prod.mk.injEq] at eo en
      obtain ⟨h1, rfl⟩ := eo
      obtain ⟨h2, rfl⟩ := en
      subst h2; subst h1
      exact side_pair w l1 (p.skel l1) cbase p.cvb b1 b2
  · intro l t t' eo en
    change sideTree w p p.old = some (l, t) at eo
    change sideTree w p p.new = some (l, t') at en
    match e1 : p.old, e2 : p.new, eo, en, hd with
    | some (l1, b1), some (l2, b2), eo, en, hd =>
      simp only [sideTree, Option.some.injEq, Prod.mk.injEq] at eo en
      obtain ⟨h1, rfl⟩ := eo
      obtain ⟨h2, rfl⟩ := en
      subst h2; subst h1
      have paired : p.change.paired = true := by
        simp only [p, placeOne, nr, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at e1 e2
        obtain ⟨_, e1', q1⟩ := e1
        obtain ⟨_, e2', q2⟩ := e2
        cases q1; cases q2
        simp [p, placeOne, Change.paired, e1', e2']
      simp only [diffRows, hr0, e1, e2, paired, ↓reduceIte] at hd
      have ne := differ_of w _ _ _ hd
      obtain ⟨o, ho', io⟩ := side_root w hcb p l1 b1 (lo l1 b1 e1) false acc
        (by simpa [termAt, e1] using ho) (by simpa [termInstsAt, e1] using hbo)
        (by simpa [termRootAt, e1] using hpo)
      obtain ⟨o', hn', io'⟩ := side_root w hcb p l1 b2 (ln l1 b2 e2) true _
        (by simpa [termAt, e2] using hn) (by simpa [termInstsAt, e2] using hbn)
        (by simpa [termRootAt, e2] using hpn)
      rw [ho', hn']
      intro same
      have := Option.some.inj same
      subst this
      exact ne (by rw [outWord_val w _ _ io _ (by have := hc.diff; simpa [p, placeOne] using this),
        outWord_val w _ _ io' _ (by have := hc.diff; simpa [p, placeOne] using this)])
  · intro i hi
    rcases hc.present with o | n
    · cases e : p.old with
      | none => exact absurd (by simpa [p, placeOne, nr] using e) o
      | some x =>
        obtain ⟨l, b'⟩ := x
        exact keyRows_bytes w p l b' (by rw [← e]; exact hko) i hi
    · cases e : p.new with
      | none => exact absurd (by simpa [p, placeOne] using e) n
      | some x =>
        obtain ⟨l, b'⟩ := x
        exact keyRows_bytes w p l b' (by rw [← e]; exact hkn) i hi
  · have a := so.2 i
    have a' := sn.2 i
    simp only [Bool.false_eq_true, ↓reduceIte] at a a'
    change (coordOf w (termAt p true (oldAt p acc).2 p.new).2 i.val : Int) =
      ((coordOf w acc i.val : Int) + (latOpt (sideTree w p p.new) i - latOpt (sideTree w p p.old) i)) % 65536
    rw [eo]
    omega

/-! ## All changes -/

theorem keyWords_toNat (w : Nat → BitVec 64) (p : Placed) (hp : ∀ i, i < 32 → (w (p.sb + i)).toNat < 256) :
    (keyWords w p).map UInt8.toNat = (List.range 32).map fun i => (w (p.sb + i)).toNat := by
  rw [keyWords, List.map_map]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (hp i (List.mem_range.1 hi))

theorem order_sound (w : Nat → BitVec 64) (p q : Placed) (hp : ∀ i, i < 32 → (w (p.sb + i)).toNat < 256)
    (hq : ∀ i, i < 32 → (w (q.sb + i)).toNat < 256) (h : ∀ r ∈ orderRows p q, r.Sat w) :
    keyWords w p < keyWords w q := by
  simp only [orderRows, List.mem_append, List.mem_singleton] at h
  have chain := ltRows_sound w ((List.range 32).map fun i => (wd (p.sb + i), wd (q.sb + i))) p.ob
    (by simp) (fun r hr => h r (.inl hr))
  have top := (eqLin_sat_iff w _ _).1 (h _ (.inr rfl))
  rw [eval_sr63, eval_const] at top
  rw [top] at chain
  have lt := chain.1 rfl
  simp only [List.map_map, Function.comp_def, eval_word] at lt
  apply lex_of_D_lt _ _ (by simp [keyWords])
  rw [keyWords_toNat w p hp, keyWords_toNat w q hq]
  exact lt

theorem stepRows_sound (w : Nat → BitVec 64) (hcb : ∀ r ∈ constRows cbase, r.Sat w) :
    ∀ (s : List Change) (b : Nat) (acc : Nat × Nat),
    (∀ c ∈ s, c.WF) → (∀ r ∈ (stepRows (place s b) acc).1, r.Sat w) →
    (∀ y ∈ stepInsts (place s b), InstSat w y) → (∀ y ∈ stepRootInsts (place s b), PInstSat w y) →
    (∀ p ∈ place s b, ChangeOk w p) ∧ Increasing ((place s b).map (keyWords w)) ∧
    ∀ i : Fin 1024, (coordOf w (stepRows (place s b) acc).2 i.val : Int) =
      ((coordOf w acc i.val : Int) +
        ((place s b).map fun p => latOpt (p.newSide w) i - latOpt (p.oldSide w) i).sum) % 65536
  | [], b, acc, _, _, _, _ => by
    refine ⟨by simp [place], trivial, fun i => ?_⟩
    simp only [place, stepRows, List.map_nil, List.sum_nil]
    have := laneOf_lt (w (accWord acc (i.val / 4))) (i.val % 4)
    simp only [coordOf]; omega
  | c :: cs, b, acc, hwf, h, hb, hp => by
    have hc := hwf c List.mem_cons_self
    simp only [place, stepRows, stepInsts, stepRootInsts, List.flatMap_cons, List.mem_append] at h hb hp ⊢
    have one := changeRows_sound w hcb c hc _ b acc (fun r hr => h r (.inl (.inl hr)))
      (fun y hy => hb y (.inl (List.mem_append.1 hy))) (fun y hy => hp y (.inl (List.mem_append.1 hy)))
    have rest := stepRows_sound w hcb cs (placeOne c (!cs.isEmpty) b).next
      (changeRows acc (placeOne c (!cs.isEmpty) b)).2
      (fun c' hc' => hwf c' (List.mem_cons_of_mem _ hc')) (fun r hr => h r (.inr hr))
      (fun y hy => hb y (.inr hy)) (fun y hy => hp y (.inr hy))
    refine ⟨?_, ?_, fun i => ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with e | e
      · subst e; exact one.1
      · exact rest.1 p e
    · cases cs with
      | nil => trivial
      | cons c' cs' =>
        simp only [place, List.map_cons] at rest h ⊢
        refine ⟨order_sound w _ _ one.1.bytes (rest.1 _ List.mem_cons_self).bytes
          (fun r hr => h r (.inl (.inr hr))), ?_⟩
        exact rest.2.1
    · rw [rest.2.2 i, one.2 i]
      simp only [List.map_cons, List.sum_cons]
      omega

/-! ## The circuit of one bank -/

/-- The child's vector: the accumulator after every change. -/
def stepAcc (s : List Change) : Nat × Nat := (stepRows (place s changesBase) parentAccA).2

/-- The parent's opening: the 800 words after the changes (`BankStep.openRowsAt`). -/
def openBase (s : List Change) : Nat := placeEnd s changesBase

open Dsig.Compiler.SlabCall (ofArxBlock ofPackedBlock) in
/-- The bank of shape `s`, its images hashed by tree openings: the AND rows, an add-rotate-xor
call block of `Blake3Arx.prog` running every side's compressions below the root, one of
`Sha256Arx.prog` running the bank hash's and the parent opening's, and a packed one of
`Blake3Arx.prog` running the sides' root compressions. Public words as `BankStep.stepCircuit`:
the 18 inner message words (parent bank hash, signature count, last blockhash) and the 8 words of
the bank hash; the parent's vector is opened from the parent bank hash, the child's is bound by
the bank hash. The last `prev` words, after the parent's opening, hold the after records of the
parent bank (`recordWords` each) that read old sides are found among; no row reads them yet. -/
def stepCircuit (s : List Change) (prev : Nat := 0) : Dsig.Compiler.SlabCall.Circuit where
  base :=
    { numWords := openBase s + 800 + prev
      pubIoWords := (List.range 18).map (BankSlab.innerMsg 0) ++
        (List.range 8).map (BankSlab.digestBase 0 + ·)
      andRows := constRows cbase ++ stepFixed (place s changesBase) parentAccA ++ BankStep.bankFixed ++
        BankStep.openFixedAt (openBase s)
      blocks := stepBlocks (place s changesBase) parentAccA ++
        [BankStep.linkBlock (stepAcc s) 56, BankStep.linkBlock parentAccA (openBase s + 16)] }
  calls := [ofArxBlock ⟨32, Blake3Arx.prog, stepInsts (place s changesBase)⟩,
    ofArxBlock ⟨32, Dsig.Curves.Sha256Arx.prog, BankSlab.bankInsts 0 ++ BankStep.openInstsAt (openBase s)⟩,
    ofPackedBlock Blake3Arx.prog (stepRootInsts (place s changesBase))]

open Dsig.Compiler.SlabCall (ofArxBlock ofPackedBlock ofArxBlock_sat ofPackedBlock_sat) in
/-- The three call blocks of a satisfying trace. -/
theorem stepCircuit_calls (s : List Change) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (stepCircuit s).Sat pubIo w) :
    (∀ y ∈ stepInsts (place s changesBase), InstSat w y) ∧
    (∀ x ∈ BankSlab.bankInsts 0 ++ BankStep.openInstsAt (openBase s), PanZk.Passkey.Sha256ArxChain.ShaSat w x) ∧
    (∀ y ∈ stepRootInsts (place s changesBase), PInstSat w y) :=
  ⟨(ofArxBlock_sat _ w).1 (h.2 _ (List.mem_cons_self ..)),
   (ofArxBlock_sat _ w).1 (h.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
   (ofPackedBlock_sat _ (by decide) _ w).1
     (h.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))⟩

/-- **What the emitted circuit of one bank says.** Every satisfying trace holds, for each change,
openings of the images of its lengths whose last chunks are open and hold the change's address as
their last 32 bytes, a pair's two openings sharing every closed chaining value and having
different outputs; addresses increase strictly; the child's coordinates are the parent's plus the
lattice hash of every new opening's output minus that of every old one's, modulo `2^16`; and the
output is `SHA-256(SHA-256(inner) ‖ child vector)`. -/
theorem stepCircuit_sound (s : List Change) (hs : ∀ c ∈ s, c.WF) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (stepCircuit s).Sat pubIo w) :
    (∀ p ∈ place s changesBase, ChangeOk w p) ∧
    Increasing ((place s changesBase).map (keyWords w)) ∧
    (∀ i : Fin 1024, (coordOf w (stepAcc s) i.val : Int) =
      ((coordOf w parentAccA i.val : Int) +
        ((place s changesBase).map fun p => latOpt (p.newSide w) i - latOpt (p.oldSide w) i).sum)
        % 65536) ∧
    PanZk.Passkey.digestBytes (BankSlab.digestOf 0 w) =
      PanZk.Passkey.sha256 (PanZk.Passkey.sha256 (BankSlab.innerOf w 0) ++
        BankSlab.serialize (laneRaw w (stepAcc s))) := by
  have rows : ∀ r ∈ (stepCircuit s).base.andRows, r.Sat w := fun r hr =>
    h.1.2.2.1 r (List.mem_append_right _ hr)
  have blks : ∀ b ∈ (stepCircuit s).base.blocks, ∀ r ∈ b.unrollAnd, r.Sat w := fun b hb r hr =>
    h.1.2.2.1 r (List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hb, hr⟩))
  obtain ⟨hb3, hsha, hroot⟩ := stepCircuit_calls s pubIo w h
  have st := stepRows_sound w (fun r hr => rows r (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr)))) s changesBase parentAccA hs
    (fun r hr => (stepRows_cov _ _ r hr).sat
      (fun x hx => rows x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))
      (fun b hb => blks b (List.mem_append_left _ hb)))
    hb3 hroot
  exact ⟨st.1, st.2.1, st.2.2,
    BankStep.laneBankRows_sound _ 0 w
      (BankStep.bankRows_sat (stepAcc s) w
        (fun r hr => rows r (List.mem_append_left _ (List.mem_append_right _ hr)))
        (blks _ (List.mem_append_right _ (List.mem_cons_self ..))))
      (fun x hx => hsha x (List.mem_append_left _ hx))⟩

/-- **The circuit opens its parent**, as `BankStep.stepCircuit_opens`. -/
theorem stepCircuit_opens (s : List Change) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (stepCircuit s).Sat pubIo w) :
    ∃ x : Bytes, x.length = 32 ∧ (BankSlab.innerOf w 0).take 32 =
      PanZk.Passkey.sha256 (x ++ BankSlab.serialize (laneRaw w parentAccA)) :=
  BankStep.openRowsAt_sound (openBase s) w
    (BankStep.openRowsAt_sat _ w (fun r hr => h.1.2.2.1 r (List.mem_append_right _ (List.mem_append_right _ hr)))
      (fun r hr => h.1.2.2.1 r (List.mem_append_left _ (List.mem_flatMap.2 ⟨_,
        List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), hr⟩))))
    (fun x hx => (stepCircuit_calls s pubIo w h).2.1 x (List.mem_append_right _ hx))

end PanZk.Solana.BankOpen
