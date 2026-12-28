-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleRenewPcsEval
import PanZk.Zkvm.CycleRenewPcsTranspose
import PanZk.Zkvm.CycleRenewPcsLinks
import PanZk.Zkvm.CycleRenewPcs
import PanZk.Zkvm.CycleRenewScalar
import Dsig.Sheetpan.MachinePcs

/-! # D12 Machine opening from the installed output rows

Check the installed path piece after continuation lowering and the two
phases of the PCS piece. Locate the actual links and canonical rows on
those pieces. Only intermediate wire values are replayed here. Deriving
all those values from the remaining row equations and the registration
allocator is a further obligation. The output comparisons, copied words
and terminal scalar equality come from the installed pieces themselves.
-/
namespace PanZk.Zkvm.CycleRenewPcsRows

open Dsig.Sheetpan Dsig.BinField Dsig.Piop Lean.Grind
open CyclePieces (reading reading_lawful)
open CycleRenewLeaf (slot)
open CycleRenewPcsLinks (paths segments)
open CycleRenewPcs
open CycleRenewMask (streams bankValue bankWeight)
open Dsig.Spine (withWord)
open Dsig.Spine.BinPcsVerify (hashLeafGf Bytes le64)
open Dsig.Spine.BinPcsPaths (canopyRoot climbPath)
open Dsig.Spine.BinPcsQueryGeneric (hashLeafExtG foldFiberG)

set_option autoImplicit false

local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

/-- The address tables constructed by the receiver, with the same scalar
call table as the mask piece. All three scalar endpoints are consecutive. -/
structure Input where
  tree : Seg
  lv : Nat
  ps : List Nat
  broadcasts : List Nat
  coeff : List Nat
  pack : Nat
  lane : Nat
  last : Nat
  expected : Nat

def cols (a : Input) := MachinePcs.template.piece
  ([0] ++ a.broadcasts ++ (List.range 15).map (fun j => 2048 + 258 + j))

def evals (a : Input) := MachinePcs.template.piece ([1,a.pack,a.lane] ++ a.coeff)

def localSeg (w : Seg) : Nat → Seg := fun _ => w

/-- Piece-local segment zero is always the same leaf. -/
structure Installed (w : Seg) (a : Input) : Prop where
  path : (paths a.lv).Holds reading (segments w a.tree)
  route : (paths a.lv).WordsHold CycleWork.ops (segments w a.tree)
  hashes : (CycleRenewPcsLinks.block a.lv).Holds CycleWork.keccakP12 a.tree
  columns : (cols a).Holds reading (localSeg w)
  transpose : (cols a).WordsHold CycleWork.ops (localSeg w)
  final : (evals a).Holds reading (localSeg w)
  scalar : CycleRenewScalar.check a.ps w = true

def tables (w : Seg) (a : Input) : Bool :=
  let p := paths a.lv
  let s := segments w a.tree
  p.checkTrace reading s &&
  CycleRenewPcsLinks.wordCheck a.lv s p.words &&
  CycleRenewPcsLinks.permutations a.lv a.tree &&
  (cols a).checkTrace reading (localSeg w) &&
  CycleVerifiedStep.Recording.checked (cols a) (localSeg w) (fun _ => 0) &&
  (evals a).checkTrace reading (localSeg w) &&
  CycleRenewScalar.check a.ps w

theorem read_tables (w : Seg) (a : Input) (ok : tables w a = true) : Installed w a := by
  simp only [tables, Bool.and_eq_true] at ok
  exact ⟨Piece.holds_of_check ok.1.1.1.1.1.1,
    CycleRenewPcsLinks.restore _ _ _ ok.1.1.1.1.1.2,
    CycleRenewPcsLinks.permuted _ _ ok.1.1.1.1.2,
    Piece.holds_of_check ok.1.1.1.2, (CycleVerifiedStep.Recording.checked_sound ok.1.1.2).1,
    Piece.holds_of_check ok.1.2, ok.2⟩

/-! ## Locate the output equations in the instantiated pieces -/

def wired (p : Piece) (i src dst : Nat) : Bool :=
  p.links.any fun l => decide (l.srcSeg = 0 ∧ l.dstSeg = 0 ∧ i < l.count) &&
    l.pairs.any fun q => decide (l.srcBase + i * 2^l.srcStride + q.1 = src ∧
      l.dstBase + i * 2^l.dstStride + q.2 = dst)

theorem wire {p : Piece} {s : Nat → Seg} (h : p.Holds reading s) {i src dst : Nat}
    (ok : wired p i src dst = true) : s 0 src = s 0 dst := by
  simp only [wired, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨l, hl, ⟨hs, hd, hi⟩, q, hq, hsrc, hdst⟩ := ok
  have e := h.2 l hl i hi q hq
  rw [hs, hd, hsrc, hdst] at e
  exact e

def equality (l n : Nat) (x y : Term) : Row :=
  { start := l, count := n, c := (Lin.mk [x,y] {}).canon }

def present (p : Piece) (sv l : Nat) (x y : Term) : Bool :=
  p.regions.any fun r => decide (r.seg = 0 ∧ r.slotVars = sv ∧ equality l 45 x y ∈ r.rows)

private theorem end_eq {F : Type} [CommRing F] {x y : F} (c : y+y = 0)
    (e : 0*0 + (x + (y + 0)) = 0) : x = y := by grind

theorem ends {p : Piece} {s : Nat → Seg} (h : p.Holds reading s) {sv l : Nat} {x y : Term}
    (ok : present p sv l x y = true) (i : Nat) (hi : i < 45) :
    x.eval reading sv (s 0) (l+i) = y.eval reading sv (s 0) (l+i) := by
  simp only [present, List.any_eq_true, decide_eq_true_eq] at ok
  obtain ⟨r, hr, hs, hw, he⟩ := ok
  have e := (h.1 r hr).1 _ he (l+i) (Nat.le_add_right _ _) (Nat.add_lt_add_left hi l)
  rw [hs, hw] at e
  simp only [equality, Lin.eval_canon reading reading_lawful] at e
  have z : Limbs.eval reading {} = 0 := reading_lawful.zero
  simp only [Lin.eval, List.foldr_cons, List.foldr_nil, z] at e
  have c := reading_lawful.char2 (y.eval reading sv (s 0) (l+i))
  exact end_eq c e

def field (w : Seg) (sv l j : Nat) := cell reading sv w l j

theorem same (w : Seg) (sv l j : Nat) :
    Term.eval reading sv w l {slot := j} = field w sv l j := by
  change reading.frob 0 (field w sv l j) = _
  rw [reading_lawful.frob, Nat.pow_zero, Semiring.pow_one]

def limb (x : BinExt320) (k : Nat) := x.1.getD k CommRingOps.zero

def unpack (x : BinExt320) : bin192.E := K192.mk3 (limb x 0) (limb x 1) (limb x 2)

def bytes (x : BinExt320) : Bytes := (List.range 4).flatMap fun j => le64 (limb x j).val

private theorem flat_eq {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

def top (s : Nat) := 49*512 + 128 + 63*s + 62
def rootWires (p : Piece) (s k : Nat) : Bool :=
  (List.range 4).all fun j => wired p 0 (8*top s+j) (CycleRenewLeaf.message (k+j))

theorem root_copy (w : Seg) (a : Input) (h : Installed w a) (s k : Nat)
    (ok : rootWires (paths a.lv) s k = true) : digest w (top s) = root w k := by
  unfold digest root
  apply flat_eq
  intro j hj
  have e : w (8*top s+j) = w (CycleRenewLeaf.message (k+j)) :=
    wire h.path (List.all_eq_true.mp ok j hj)
  rw [e]
  rfl

/-- Last selector and final climb for each tree. -/
def mux (s : Nat) := 331+63*s+62
def node (s : Nat) := 287+9*s+(8-2*s)

def joins (p : Piece) (s : Nat) := present p 9 4 {slot := mux s} {slot := node s}

theorem climb_eq (w : Seg) (a : Input) (h : Installed w a) (s i : Nat) (hi : i < 45)
    (ok : joins (paths a.lv) s = true) :
    bytes (field w 9 (4+i) (mux s)) = bytes (field w 9 (4+i) (node s)) := by
  have e := ends h.path ok i hi
  rw [same, same] at e
  exact congrArg bytes e

/-- The three final scalar rows of the second fold read the packed limbs
at 73 + 732 + 18 + 48 + 36 - 3. -/
def foldTerm (j : Nat) : Term := { slot := (904+j)/5, gf := some ((904+j)%5) }
def foldRows (p : Piece) :=
  (List.range 3).all fun j => present p 9 4 (foldTerm j) {slot := 270+j}

def folded (w : Seg) (i : Nat) : bin192.E :=
  let v := fun j => limb ((foldTerm j).eval reading 9 w (4+i)) 0
  K192.mk3 (v 0) (v 1) (v 2)

theorem fold_eq (w : Seg) (a : Input) (h : Installed w a) (i : Nat) (hi : i < 45)
    (ok : foldRows (paths a.lv) = true) : out w i = folded w i := by
  have e (j : Nat) (hj : j < 3) : field w 9 (4+i) (270+j) =
      (foldTerm j).eval reading 9 w (4+i) := by
    have f := ends h.path (List.all_eq_true.mp ok j (List.mem_range.mpr hj)) i hi
    rw [same] at f
    exact f.symm
  have f (j : Nat) (hj : j < 3) : limb ((foldTerm j).eval reading 9 w (4+i)) 0 =
      GF2_64.ofNat (w (8*(base i + (270+j)))).toNat := by
    rw [← e j hj, Nat.mul_comm 8]
    rfl
  unfold folded
  dsimp only
  rw [f 0 (by decide), f 1 (by decide), f 2 (by decide)]
  rfl

/-- The stride-four term of the final evaluation row reaches column 474
of the corresponding 512-slot path-output lane. -/
def expectedTerm (start : Nat) : Term :=
  { slot := 90, lane := .stride4 ((771 : Int) - (4 * start : Nat)) }

def terminalRow (a : Input) := present (evals a) 7 a.lane (expectedTerm a.lane) {slot := 127}

theorem terminal_eq (w : Seg) (a : Input) (h : Installed w a) (i : Nat) (hi : i < 45)
    (ok : terminalRow a = true) :
    field w 9 (192+i) 474 = field w 7 (a.lane+i) 127 := by
  have e := ends h.final ok i hi
  rw [same] at e
  change reading.frob 0 (field w 7 ((expectedTerm a.lane).lane.resolve (a.lane+i)) 90) =
    field w 7 (a.lane+i) 127 at e
  have addr : ((expectedTerm a.lane).lane.resolve (a.lane+i)) * 2^7 + 90 =
      (192+i)*2^9 + 474 := by
    simp only [expectedTerm, LaneRef.resolve]
    omega
  rw [reading_lawful.frob, Nat.pow_zero, Semiring.pow_one] at e
  unfold field cell at e ⊢
  rw [addr] at e
  exact e

/-! ## Decoding the intermediate wires

The checks below compare values on one concrete table. In particular the
tree replay stops before comparing the selected digest to the climb, and
the arithmetic replays stop on opposite sides of each equality row.
They do not establish that every satisfying trace has those wire values.
-/

def drawAddr (i : Nat) := 8192 + 17*110+1+i
def raw (i : Nat) := 8*(base i+473)
def pos (w : Seg) (i : Nat) := (w (raw i)).toBitVec.toNat % 2^14

theorem position (w : Seg) (a : Input) (h : Installed w a) (i : Nat) (hi : i < 45)
    (ok : wired (paths a.lv) i (drawAddr i) (raw i) = true) : pos w i = index w i := by
  have e : w (drawAddr i) = w (raw i) := wire h.path ok
  rw [pos, ← e, (draw_address w i hi).1]
  rfl

def boundaries (p : Piece) :=
  rootWires p 0 98 && rootWires p 1 1002 && joins p 0 && joins p 1 && foldRows p &&
  (List.range 45).all (fun i => wired p i (drawAddr i) (raw i))

def evalPorts (w : Seg) (a : Input) :=
  terminalRow a && CycleRenewPcsEval.rows (evals a) a.lane a.pack &&
    (List.range 129).all fun j => decide
      (CycleRenewPcsEval.val w 0 a.pack 0 j = (finalCoeffs w).getD j 0)

theorem lane_eval (w : Seg) (a : Input) (h : Installed w a) (i : Nat) (hi : i < 45)
    (e : evalPorts w a = true) (q : Nat) (c : CycleRenewPcsEval.coords w a.lane i q = true) :
    unpack (field w 9 (192+i) 474) = terminalAt w q := by
  simp only [evalPorts, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at e
  rw [terminal_eq w a h i hi e.1.1]
  exact CycleRenewPcsEval.evaluated h.final hi e.1.2 c (fun j hj => e.2 j hj)

def replayQuery (w : Seg) (a : Input) (i : Nat) : Bool :=
  let q := pos w i
  let v := fun j => bytes (field w 9 (4+i) j)
  (canopy w 0)[q >>> 8]? == some (v (mux 0)) &&
  v (node 0) == climbPath suite 0 0 q (hashLeafGf suite 0 q (symbols w i)) (siblings w i 0) &&
  (canopy w 1)[(q/4) >>> 6]? == some (v (mux 1)) &&
  v (node 1) == climbPath suite 1 0 (q/4) (hashLeafExtG suite 1 (q/4) (fiber w i)) (siblings w i 1) &&
  decide (folded w i = foldFiberG tws (folds w) (q/4) 2 6 (fiber w i)) &&
  decide (unpack (field w 9 (192+i) 474) = out w i) &&
  CycleRenewPcsEval.coords w a.lane i (q/4)

theorem query (w : Seg) (a : Input) (h : Installed w a) (i : Nat) (hi : i < 45)
    (bo : boundaries (paths a.lv) = true) (last : evalPorts w a = true)
    (ok : replayQuery w a i = true) : PathRows w i := by
  simp only [boundaries, Bool.and_eq_true, List.all_eq_true, List.mem_range] at bo
  have q := position w a h i hi (bo.2 i hi)
  have p := climb_eq w a h 0 i hi bo.1.1.1.2
  have r := climb_eq w a h 1 i hi bo.1.1.2
  simp only [replayQuery, q, p, r, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1.1.1.trans (congrArg some ok.1.1.1.1.1.2),
    ok.1.1.1.1.2.trans (congrArg some ok.1.1.1.2),
    (fold_eq w a h i hi bo.1.2).trans ok.1.1.2,
    ok.1.2.symm.trans (lane_eval w a h i hi last _ ok.2)⟩

def replayTrees (w : Seg) (a : Input) :=
  canopyRoot suite 0 8 6 (canopy w 0) == digest w (top 0) &&
  canopyRoot suite 1 6 6 (canopy w 1) == digest w (top 1) &&
  (List.range 45).all (replayQuery w a)

theorem trees (w : Seg) (a : Input) (h : Installed w a)
    (bo : boundaries (paths a.lv) = true) (last : evalPorts w a = true)
    (ok : replayTrees w a = true) : Trees w := by
  simp only [replayTrees, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
  have br := bo
  simp only [boundaries, Bool.and_eq_true] at br
  exact ⟨ok.1.1.trans (root_copy w a h 0 98 br.1.1.1.1.1),
    ok.1.2.trans (root_copy w a h 1 1002 br.1.1.1.1.2),
    fun i hi => query w a h i hi bo last (ok.2 i hi)⟩

def lifted (u j : Nat) := (192+u)*4096+j

def lifts (p : Piece) :=
  (List.range 64).all fun u => (List.range 3).all fun j =>
    wired p (u/2) (CycleRenewLeaf.message (738+3*u+j)) (lifted u j)

theorem transpose (w : Seg) (a : Input) (h : Installed w a)
    (lk : lifts (cols a) = true) (ok : CycleRenewPcsTranspose.rows (cols a) = true) :
    TransparentOpeningClaim.Transposed bin192 (columns w) 738 2 0 := by
  apply columns_checked
  simp only [lifts, checkColumns, List.all_eq_true, List.mem_range, beq_iff_eq] at lk ⊢
  intro k hk u hu
  have e : w (CycleRenewLeaf.message (738+3*u+k/64)) = w (lifted u (k/64)) :=
    wire h.columns (lk u hu _ (by omega))
  have b := CycleRenewPcsTranspose.bit h.transpose ok (k/64) (k%64) u (by omega) (by omega) hu
  change (columns w 2 (0+3*k)).toNat.testBit u =
    (w (CycleRenewLeaf.message (738+3*u+k/64))).toBitVec.toNat.testBit (k%64)
  rw [e, columns, ite_eq_left rfl, ite_eq_left (by omega), show (0+3*k)/3 = k by omega,
    Nat.add_assoc ((192+k%64)*4096)]
  exact b

def lhs (w : Seg) := lastClaim w (withWord 1 (eta w) (sigma w) (some (bankValue w)))
def rhs (w : Seg) := low w * withWord 1 (eta w) (frobWeight w) (some (bankWeight w))

def scalarPorts (a : Input) :=
  (List.range 3).all fun j => CycleRenewScalar.linked a.ps (a.last+j) (a.expected+j)

local instance : DecidableEq CycleRenewLeaf.Triple := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩
  rw [CycleRenewLeaf.Triple.mk.injEq]
  infer_instance

def replayClaim (w : Seg) (a : Input) :=
  decide (separate (lhs w) = CycleRenewLeaf.triple (slot w) a.last) &&
  decide (separate (rhs w) = CycleRenewLeaf.triple (slot w) a.expected)

theorem claim (w : Seg) (a : Input) (h : Installed w a)
    (lk : scalarPorts a = true) (ok : replayClaim w a = true) : lhs w = rhs w := by
  simp only [scalarPorts, List.all_eq_true, List.mem_range] at lk
  simp only [replayClaim, Bool.and_eq_true, decide_eq_true_eq] at ok
  apply separate_inj
  rw [ok.1, ok.2, CycleRenewLeaf.triple, CycleRenewLeaf.triple]
  rw [CycleRenewLeaf.Triple.mk.injEq]
  exact ⟨CycleRenewScalar.link h.scalar (lk 0 (by decide)),
    CycleRenewScalar.link h.scalar (lk 1 (by decide)),
    CycleRenewScalar.link h.scalar (lk 2 (by decide))⟩

def shape (a : Input) :=
  decide (a.broadcasts.length = 102 ∧ a.coeff.length = 387 ∧
    26624 ≤ a.pack ∧ a.lane = (a.pack + 258 + 127)/128 ∧ a.lane+45 ≤ 768) &&
  CycleRenewPcsLinks.layout a.lv (paths a.lv) &&
  ((cols a).regions.map (·.rows.length) == [527]) &&
  ((evals a).regions.map (·.rows.length) == [258,129])

def check (w : Seg) (a : Input) :=
  shape a && tables w a && boundaries (paths a.lv) && evalPorts w a &&
    lifts (cols a) && scalarPorts a && replayTrees w a && CycleRenewPcsTranspose.rows (cols a) && replayClaim w a

theorem installed (w : Seg) (a : Input) (ok : check w a = true) : Installed w a := by
  simp only [check, Bool.and_eq_true] at ok
  exact read_tables w a ok.1.1.1.1.1.1.1.2

theorem checked (w : Seg) (a : Input) (ok : check w a = true) : CycleRenewPcs.check w = true := by
  have h := installed w a ok
  simp only [check, Bool.and_eq_true] at ok
  apply (check_iff w).mpr
  exact ⟨trees w a h ok.1.1.1.1.1.1.2 ok.1.1.1.1.1.2 ok.1.1.2,
    transpose w a h ok.1.1.1.1.2 ok.1.2, claim w a h ok.1.1.1.2 ok.2⟩

#guard boundaries (paths 12)
#guard !(present (paths 12) 9 4 (foldTerm 0) {slot := 271})

#assert_std_axioms read_tables wire ends root_copy climb_eq fold_eq terminal_eq position lane_eval
  query trees transpose claim installed checked

end PanZk.Zkvm.CycleRenewPcsRows
