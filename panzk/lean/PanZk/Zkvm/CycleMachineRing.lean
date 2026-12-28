-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.MachineRing
import PanZk.Zkvm.CycleRenew

/-! # The ring piece installed by machine_leaf::install

The local segments are the receiver and Work.Base, in that order. Both
widths use the same 32 lanes and draw 110. Only the expanded width copies
public words into scalar slots. The separate replay reads the very same
work ports and receiver as the template.
-/
namespace PanZk.Zkvm.CycleMachineRing

open Dsig.Sheetpan Lean.Grind
open CycleWork CycleVerifiedStep CycleCounter CycleRenewLeaf
open CyclePieces (reading reading_lawful)
open CycleRenew (ports)

set_option autoImplicit false

def piece (expanded : Bool) : Piece :=
  MachineRing.template.piece ((if expanded then 26 else 20) :: ports.stateOut.take 37)

def segments (w work : Seg) : Nat → Seg := fun i => if i = 0 then w else work

def state (work : Seg) : List Word := ports.stateOut.map fun i => word (work i)

/-- Includes the region's unpacked tails and both link ranges. This
piece has no statement publishes of its own. -/
def check (expanded : Bool) (w work : Seg) : Bool :=
  (piece expanded).checkTrace reading (segments w work) &&
  Recording.checked (piece expanded) (segments w work) (fun _ => 0)

theorem installed {expanded : Bool} {w work : Seg} (h : check expanded w work = true) :
    (piece expanded).Holds reading (segments w work) ∧
    (piece expanded).WordsHold ops (segments w work) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨Piece.holds_of_check a, (Recording.checked_sound b).1⟩

/-! Read the lists before sorting. The emitted forms use canon, whose
evaluation preserves their sums in characteristic two. -/

private def localSum (js : List Nat) : Lin := { terms := js.map fun j => {slot := j} }

private def mulRow (a b : List Nat) (dst : Nat) : Row :=
  { start := 0, count := 32, a := (localSum a).canon,
    b := { terms := b.map fun j => {slot := j, lane := .fixed 32} },
    c := (localSum [dst]).canon }

private def sumRow (xs : List Nat) : Row :=
  { start := 0, count := 32, c := (localSum xs).canon }

private def rows : List Row :=
  [mulRow [0,3] [0] 6, mulRow [1,4] [1] 7, mulRow [2,5] [2] 8,
   mulRow [0,1,3,4] [0,1] 9, mulRow [0,2,3,5] [0,2] 10, mulRow [1,2,4,5] [1,2] 11,
   sumRow [0,6,7,8,11,12], sumRow [1,6,9,11,13], sumRow [2,6,7,10,14]]

private theorem fields (expanded : Bool) :
    ((piece expanded).regions.map fun r => (r.seg,r.slotVars,r.rows)) = [(0,4,rows)] := by
  cases expanded <;> rfl

private theorem term (w : Seg) (l j : Nat) (p : LaneRef) :
    Term.eval reading 4 w l {slot := j, lane := p} = slot w (16 * p.resolve l + j) := by
  simp only [Term.eval, reading_lawful.frob, Nat.pow_zero, Semiring.pow_one]
  unfold cell slot
  rw [show 2^4 = (16 : Nat) by decide, Nat.mul_comm (p.resolve l) 16, Nat.mul_comm _ 8]
  rfl

private theorem solve {x y : LineFold.E} (e : x + y = 0) : y = x := by grind

private theorem equations_of_rows (w : Seg) (i : Nat) (hi : i < 32)
    (h : ∀ r ∈ rows, r.Holds reading 4 w) : equations w i := by
  have atLane (r : Row) (hr : r ∈ rows) :
      r.a.eval reading 4 w i * r.b.eval reading 4 w i + r.c.eval reading 4 w i = 0 := by
    have size : r.start = 0 ∧ r.count = 32 := by
      simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h|h|h|h|h|h|h|h|h <;> subst r <;> exact ⟨rfl,rfl⟩
    exact h r hr i (by rw [size.1]; omega) (by rw [size.1,size.2]; omega)
  have z : Limbs.eval reading {} = 0 := reading_lawful.zero
  simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true, mulRow, sumRow, localSum, Lin.eval_canon reading reading_lawful] at atLane
  simp only [Lin.eval, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, term, LaneRef.resolve, z, Semiring.add_zero,
    Semiring.zero_mul] at atLane
  obtain ⟨p,q,r,s,t,u,a,b,c⟩ := atLane
  simp only [equations, laneRows, lane, triple, challenge,
    show 2*i/2 = i by omega, show 2*i%2 = 0 by omega,
    show (2*i+1)/2 = i by omega, show (2*i+1)%2 = 1 by omega,
    Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
  refine ⟨solve p, solve q, solve r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [solve s]; grind
  · rw [solve t]; grind
  · rw [solve u]; grind
  · grind
  · grind
  · grind

theorem lanes {expanded : Bool} {w work : Seg} (ok : check expanded w work = true) :
    (List.range 32).all (laneCheck w) = true := by
  have mem : (0,4,rows) ∈ ((piece expanded).regions.map fun r => (r.seg,r.slotVars,r.rows)) :=
    by rw [fields]; exact List.mem_cons_self
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
  simp only [Prod.mk.injEq] at eq
  have got := ((installed ok).1.1 r hr).1
  rw [eq.1, eq.2.1, eq.2.2] at got
  apply List.all_eq_true.mpr
  intro i hi
  exact decide_eq_true (equations_of_rows w i (List.mem_range.mp hi) got)

private def zeroRow (start count k : Nat) : WRow :=
  { start, count, c := {terms := [{word := k}]} }

private def pads (start count slots first : Nat) : List WRow :=
  (List.range slots).flatMap fun j =>
    (List.range (5-first)).map fun k => zeroRow start count (8*j+first+k)

private def bits (expanded : Bool) : WRegion :=
  { seg := 0, laneVars := if expanded then 13 else 7, wordVars := 7,
    rows := pads 0 32 6 1 ++ (pads 32 6 3 1 ++ (pads 38 1 1 3 ++
      [{start := 78, count := 1, a := {terms := [{word := 78}]}, b := {const := 1048575}}])) }

private def upper : WRegion :=
  { seg := 0, laneVars := 17, wordVars := 3,
    rows := (List.range 4).map fun j => zeroRow 1280 37 (1+j) }

private theorem words (expanded : Bool) :
    (piece expanded).words = bits expanded :: (if expanded then [upper] else []) := by
  cases expanded <;> rfl

private theorem zero_word {seg : Nat → Seg} {v start count k : Nat}
    (h : (zeroRow start count k).Holds ops v seg 0) (i : Nat)
    (lo : start ≤ i) (hi : i < start + count) : seg 0 (i * 2^v + k) = 0 := by
  have e := h i lo hi
  simpa only [zeroRow, WLin.eval, WRow.crossVal, List.foldl_cons, List.foldl_nil,
    LaneRef.resolve, ops_zero, show UInt64.ofNat 0 = 0 from rfl,
    UInt64.zero_xor, UInt64.and_zero] using e

private theorem padded {seg : Nat → Seg} {start count slots first : Nat}
    (h : ∀ r ∈ pads start count slots first, r.Holds ops 7 seg 0)
    (i j m : Nat) (lo : start ≤ i) (hi : i < start+count) (hj : j < slots)
    (a : first ≤ m) (b : m < 5) : seg 0 (8 * (16*i+j) + m) = 0 := by
  have mem : zeroRow start count (8*j+first+(m-first)) ∈ pads start count slots first :=
    List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,
      List.mem_map.mpr ⟨m-first,List.mem_range.mpr (by omega),rfl⟩⟩
  have e := zero_word (h _ mem) i lo hi
  rw [show i * 2^7 + (8*j+first+(m-first)) = 8 * (16*i+j) + m by omega] at e
  exact e

theorem padding {expanded : Bool} {w work : Seg} (ok : check expanded w work = true) :
    (w (draw 110 0) &&& 1048575) = 0 ∧ cleanSlots w := by
  have h := (installed ok).2
  unfold Piece.WordsHold at h
  rw [words] at h
  have hr := h _ List.mem_cons_self
  simp only [bits, WRegion.Holds, List.forall_mem_append, List.forall_mem_singleton] at hr
  refine ⟨?_, fun i hi j hj m a b => padded hr.1 i j m (Nat.zero_le _) hi hj a b,
    fun i hi j hj m a b => padded hr.2.1 (32+i) j m (by omega) (by omega) hj a b,
    fun m a b => padded hr.2.2.1 38 0 m (by decide) (by decide) (by decide) a b⟩
  have e := hr.2.2.2 78 (by decide) (by decide)
  simp only [WLin.eval, WRow.crossVal, List.foldl_cons, List.foldl_nil, LaneRef.resolve,
    ops_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.zero_xor, UInt64.xor_zero] at e
  exact e

private def copyRange (base count : Nat) : Link :=
  { srcSeg := 1, dstSeg := 0, dstBase := 8 * (1280 + base), copy := false,
    pairs := (List.range count).map fun i => (base+i,8*i) }

private theorem links : (piece true).links = [copyRange 0 32, copyRange 32 5] := rfl

private theorem copied {w work : Seg} {base count i : Nat}
    (h : (copyRange base count).Holds (segments w work)) (lo : base ≤ i) (hi : i < base+count) :
    w (8*(1280+i)) = work i := by
  have e := h 0 (show 0 < 1 by decide) (base+(i-base), 8*(i-base))
    (List.mem_map.mpr ⟨i-base,List.mem_range.mpr (by omega),rfl⟩)
  simp only [copyRange, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.add_sub_of_le lo] at e
  rw [show 8*(1280+base) + 8*(i-base) = 8*(1280+i) by omega] at e
  exact e.symm

theorem public_words {w work : Seg} (ok : check true w work = true) :
    (∀ i < 37, w (8*(1280+i)) = UInt64.ofBitVec ((state work).getD i 0)) ∧
    (∀ i < 37, ∀ j, 1 ≤ j → j < 5 → w (8*(1280+i)+j) = 0) := by
  obtain ⟨⟨_,l⟩,h⟩ := installed ok
  rw [links] at l
  unfold Piece.WordsHold at h
  rw [words] at h
  constructor
  · intro i hi
    have e : w (8*(1280+i)) = work i := by
      by_cases small : i < 32
      · exact copied (l _ List.mem_cons_self) (Nat.zero_le _) small
      · exact copied (l _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by omega) hi
    rw [e]
    have lt : i < (List.range 37).length := by simpa using hi
    simp only [state, ports, List.getD, List.getElem?_map, List.getElem?_append_left lt,
      List.getElem?_eq_getElem lt, List.getElem_range, Option.map_some, Option.getD_some]
    rfl
  · intro i hi j a b
    have hu : upper.Holds ops (segments w work) := h upper (by simp)
    have e := zero_word (hu _ (List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),rfl⟩))
      (1280+i) (by omega) (by omega)
    change w ((1280+i) * 2^3 + (1+(j-1))) = 0 at e
    rw [show (1280+i) * 2^3 + (1+(j-1)) = 8*(1280+i)+j by omega] at e
    exact e

/-- The squeeze destinations belong to the transcript recorder outside
MachineRing. Replay every output word, including unused rate words. -/
def replay (input : Nat → UInt64) (w : Seg) :
    List (Nat × Bool) → Dsig.Emit.KeccakState → Nat → Nat → Bool
  | [], _, _, _ => true
  | (n,d) :: rest, st, i, k =>
    let out := Dsig.Emit.Duplex.call st ((List.range n).map fun j => input (i+j))
    (!d || (List.range 17).all fun j =>
      decide (w (draw k j) = Dsig.Emit.Duplex.wordAt (Dsig.Emit.Duplex.output out) j)) &&
    replay input w rest out (i+n) (if d then k+1 else k)

theorem replay_sound (input : Nat → UInt64) (w : Seg) (cs : List (Nat × Bool))
    (st : Dsig.Emit.KeccakState) (i k : Nat) (h : replay input w cs st i k = true) :
    tape input w cs st i k := by
  induction cs generalizing st i k with
  | nil => trivial
  | cons head rest ih =>
    obtain ⟨n,d⟩ := head
    rw [replay] at h
    obtain ⟨step,more⟩ := Bool.and_eq_true_iff.mp h
    rw [tape]
    refine ⟨?_, ih _ _ _ more⟩
    intro hd
    simpa only [hd, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] using step

def run (expanded : Bool) (header : List UInt64) (w work : Seg) : Bool :=
  check expanded w work &&
  replay (absorb header (state work) w) w calls {} 0 0

theorem sound {expanded : Bool} {header : List UInt64} {w work : Seg}
    (ok : run expanded header w work = true) : checks header (state work) w := by
  obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨replay_sound _ _ _ _ _ _ t, (padding h).1, (padding h).2, lanes h⟩

/-- A nonzero trace of the ring piece in isolation. The first input
survives a zero challenge. Changing only the last public word is visible
to the expanded registration and irrelevant to the small one. -/
private def exampleLane (i : Nat) : UInt64 :=
  if i = 0 ∨ i = 8*12 then 1 else if i = 8*(1280+36) then 42 else 0

#guard (piece false).checkLinks (segments exampleLane (fun _ => 0))
#guard check true exampleLane (fun i => if i = 36 then 42 else 0)
#guard !((piece true).checkLinks (segments exampleLane (fun _ => 0)))
#guard !(Recording.checked (piece false)
  (segments (fun i => if i = draw 110 0 then 1 else exampleLane i) (fun _ => 0)) (fun _ => 0))

/-- The first product and the last copy are observable. -/
theorem reject_product {expanded : Bool} {w work : Seg}
    (bad : slot w 6 ≠ (slot w 0 + slot w 3) * slot w 512) :
    check expanded w work ≠ true := fun ok =>
  bad (readLanes w (lanes ok) 0 (by decide)).1

theorem reject_last {w work : Seg} (bad : w 10528 ≠ work 36) :
    check true w work ≠ true := fun ok => bad ((public_words ok).1 36 (by decide))

#assert_std_axioms installed lanes padding public_words replay_sound sound reject_product reject_last

end PanZk.Zkvm.CycleMachineRing
