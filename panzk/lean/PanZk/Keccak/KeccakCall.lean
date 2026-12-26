import PanZk.Keccak.Keccak256Slab
import Dsig.Compiler.SlabCallKeccak
import Dsig.Compiler.SlabRunKeccak
import Dsig.Compiler.SlabPiece

/-!
# `Keccak-f[1600]` as a declared coprocessor, and its 600-row slot as a gadget

`keccakFCo` is the coprocessor a circuit calls for a full Keccak permutation: 25 input words,
25 output words, `out = keccakF in` (`Dsig.Compiler.SlabKeccak.keccakF`, which `keccakFArray_bridge`
identifies with the FIPS 202 reference). `dsig_slab::slab_circuit` runs the tag
`keccak-f1600` with `KeccakInPlaceCo` (`Variant::Keccak24`) on the circuit's own words: the
Keccak-GKR reads the 25 input and 25 output words where they are and commits nothing between
them.

`gadget` says the 625-word slot `Keccak256Slab.emitKeccakF` writes (25 input words, 23 interior
states, 25 output words; 600 chi rows) is that coprocessor written as rows. So
`SlabCall.lift gadget bases c` replaces the slots of any circuit built with
`Keccak256Slab.allocKeccakFSlots` (`keccak256FlatW`, `TrieKeccak.keccakLayW`, ...) by calls, and
the circuit's theorem carries over by `SlabCall.lift_carries`. `slotBases` finds the slots of a
circuit; `liftKeccak` is the whole pass: lift (`liftFast`, which checks the slots' rows in order, in time
linear in the circuit, and returns what `SlabCall.lift gadget` does), then drop the 575 interior
words of each slot.
-/

namespace PanZk.Keccak.KeccakCall

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabKeccak
open PanZk.Keccak.Keccak256Slab

set_option autoImplicit false

/-- The slot of `emitKeccakF`: state `n` of the permutation at words `25 n ..< 25 n + 25`. -/
def keccakFSlot : Slot where
  size := 625
  ins := List.range 25
  outs := (List.range 25).map (600 + ·)
  interior := fun j => decide (25 ≤ j) && decide (j < 600)
  rows := emitKeccakF
  fill := fun w base j => keccakFRounds (j / 25) (fun i => w (base + i)) (j % 25)

theorem interior_iff (j : Nat) : keccakFSlot.interior j = true ↔ 25 ≤ j ∧ j < 600 := by
  simp [keccakFSlot]

theorem ins_getD (w : Nat → BitVec 64) (base j : Nat) (hj : j < 25) :
    ((keccakFSlot.ins.map fun j => w (base + j)).getD j 0) = w (base + j) := by
  simp [keccakFSlot, List.getD_eq_getElem?_getD, hj]

theorem outs_getD (w : Nat → BitVec 64) (base k : Nat) (hk : k < 25) :
    ((keccakFSlot.outs.map fun j => w (base + j)).getD k 0) = w (base + 600 + k) := by
  simp [keccakFSlot, List.getD_eq_getElem?_getD, hk, Nat.add_assoc]

/-- **The 600 chi rows of a slot are `keccakFCo` on its first and last states.** -/
def gadget : Gadget keccakFCo where
  toSlot := keccakFSlot
  interior_lt := fun j hj => by
    have := (interior_iff j).1 hj
    show j < 625
    omega
  sound := by
    intro base w h
    have ho := PermOk.out (w := w) (base := base) h
    refine ⟨by simp [keccakFSlot], by simp [keccakFSlot], ?_⟩
    intro k hk
    rw [outs_getD w base k hk, ho k hk]
    exact keccakFRounds_congr (fun j hj => (ins_getD w base j hj).symm) 24 k hk
  complete := by
    intro base w w' hrel hslot
    obtain ⟨_, _, hout⟩ := hrel
    have hst : ∀ n, n ≤ 24 → ∀ i, i < 25 →
        w' (base + 25 * n + i) = keccakFRounds n (fun j => w (base + j)) i := by
      intro n hn i hi
      have h := hslot (25 * n + i) (show 25 * n + i < 625 by omega)
      rw [← Nat.add_assoc] at h
      rw [h]
      by_cases hint : keccakFSlot.interior (25 * n + i) = true
      · simp only [hint, ↓reduceIte]
        show keccakFRounds ((25 * n + i) / 25) _ ((25 * n + i) % 25) = _
        rw [show (25 * n + i) / 25 = n by omega, show (25 * n + i) % 25 = i by omega]
      · simp only [hint, Bool.false_eq_true, ↓reduceIte]
        have hno : ¬ (25 ≤ 25 * n + i ∧ 25 * n + i < 600) := fun h' => hint ((interior_iff _).2 h')
        rcases (show n = 0 ∨ n = 24 by omega) with rfl | rfl
        · rfl
        · have := hout i hi
          rw [outs_getD w base i hi] at this
          rw [show base + 25 * 24 + i = base + 600 + i by omega, this]
          exact keccakFRounds_congr (fun j hj => ins_getD w base j hj) 24 i hi
    refine (keccakF_sat_iff base w').2 fun k hk i hi => ?_
    rw [hst (k + 1) (by omega) i hi, keccakFRounds_succ]
    exact keccakRoundBV_congr _ (fun j hj => (hst k (by omega) j hj).symm) i

/-- The base of the slot whose first chi row `r` is, read off the word the row defines. The
search is not trusted: `SlabCall.lift` checks every slot it is given. -/
def anchor (r : SlabAndRow) : Option Nat :=
  match r.c.terms with
  | (i, .id) :: _ => if 25 ≤ i ∧ chiRow (i - 25) (rcF 0) 0 = r then some (i - 25) else none
  | _ => none

/-- The slots of a circuit, in row order. -/
def slotBases (c : SlabCircuit) : List Nat := c.andRows.filterMap anchor

/-- `SlabCall.rowsOk` checked in order: the rows of each slot, in the circuit's order, are its
rows. Linear in the rows, where `rowsOk`'s membership tests are quadratic. -/
def rowsInOrder (s : Slot) (bases : List Nat) (rows : List SlabAndRow) : Bool :=
  let tagged := rows.map fun r => (rowSlot s bases r, r)
  bases.all fun b => (tagged.filter fun t => t.1 == some b).map (·.2) == s.rows b

theorem rowsOk_of_inOrder {s : Slot} {bases : List Nat} {rows : List SlabAndRow}
    (h : rowsInOrder s bases rows = true) : rowsOk s bases rows = true := by
  unfold rowsInOrder at h
  unfold rowsOk
  simp only [List.all_eq_true, beq_iff_eq] at h ⊢
  intro b hb
  rw [h b hb]
  simp [List.all_eq_true]

/-- `SlabCall.liftOk` with the rows checked in order. -/
def liftOkFast (s : Slot) (bases : List Nat) (c : SlabCircuit) : Bool :=
  c.blocks.isEmpty && slotsDisjoint s.size bases &&
  (otherWords c).all (fun i => (slotOf s bases i).isNone) &&
  rowsInOrder s bases c.andRows

/-- `SlabCall.lift gadget` with the rows checked in order (`liftFast_eq`): what a receiver
recomputes, in time linear in the circuit. -/
def liftFast (bs : List Nat) (c : SlabCircuit) : Option Circuit :=
  if liftOkFast keccakFSlot bs c then
    some { base := { c with andRows := c.andRows.filter fun r => (rowSlot keccakFSlot bs r).isNone }
           calls := [⟨keccakFCo, bs.map fun b => Family.one (keccakFSlot.ins.map (b + ·))
             (keccakFSlot.outs.map (b + ·))⟩] }
  else none

theorem liftFast_eq {bs : List Nat} {c : SlabCircuit} {c1 : Circuit} (h : liftFast bs c = some c1) :
    lift gadget bs c = some c1 := by
  unfold liftFast at h
  split at h
  · next hok =>
    have hok' : liftOk gadget.toSlot bs c = true := by
      unfold liftOkFast at hok
      unfold liftOk
      simp only [Bool.and_eq_true] at hok ⊢
      exact ⟨hok.1, rowsOk_of_inOrder hok.2⟩
    unfold lift
    simp only [hok', ↓reduceIte]
    exact h
  · cases h

/-- Call the Keccak coprocessor for every slot of `c`, and drop the words nothing reads. -/
def liftKeccak (c : SlabCircuit) : Option Circuit :=
  (liftFast (slotBases c) c).bind Circuit.compact

/-- **A theorem about a circuit holds of its lifted form.** Who discharges `h`: the emitter,
which writes `c'` only when `liftKeccak` returns it. -/
theorem liftKeccak_carries (c : SlabCircuit) (c' : Circuit) (h : liftKeccak c = some c')
    (pubIo : List (BitVec 64)) (Spec : Prop) (hspec : ∀ w, c.Sat pubIo w → Spec)
    (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) : Spec := by
  unfold liftKeccak at h
  cases hl0 : liftFast (slotBases c) c with
  | none => simp [hl0] at h
  | some c1 =>
    rw [hl0] at h
    have hl := liftFast_eq hl0
    exact compact_carries c1 c' h pubIo Spec
      (fun w1 h1 => lift_carries gadget (slotBases c) c c1 hl pubIo Spec hspec w1 h1) w hs

/-- The witness of `c` that a witness `w` of `liftKeccak c` stands for: each kept word read back at
its rank, and the interior of every Keccak-f slot filled by the permutation from its ports. -/
def liftW (c : SlabCircuit) (w : Nat → BitVec 64) : Nat → BitVec 64 :=
  match liftFast (slotBases c) c with
  | some c1 => fillW gadget.toSlot (slotBases c) (fun i => w (c1.rank.getD i 0))
  | none => w

/-- **A witness of the lifted circuit gives a witness of the circuit**, the one `liftW` reads off
it. Who discharges `h`: the emitter, as in `liftKeccak_carries`. -/
theorem liftKeccak_sound (c : SlabCircuit) (c' : Circuit) (h : liftKeccak c = some c')
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) :
    c.Sat pubIo (liftW c w) := by
  unfold liftKeccak at h
  unfold liftW
  cases hl0 : liftFast (slotBases c) c with
  | none => simp [hl0] at h
  | some c1 =>
    rw [hl0] at h
    simp only [Option.bind_some] at h
    unfold Circuit.compact at h
    by_cases hok : c1.compactOk = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at h
      subst h
      unfold Circuit.compactOk at hok
      simp only [Bool.and_eq_true] at hok
      exact (lift_sound gadget (slotBases c) c c1 (liftFast_eq hl0) pubIo _
        (rename_sound _ _ c1 hok.1 pubIo w hs)).1
    · simp [hok] at h

/-- `liftKeccak_carries` for a statement about the witness: it holds of the witness of `c` that
the lifted circuit's witness stands for (`liftW`). -/
theorem liftKeccak_carriesW (c : SlabCircuit) (c' : Circuit) (h : liftKeccak c = some c')
    (pubIo : List (BitVec 64)) (Spec : (Nat → BitVec 64) → Prop) (hspec : ∀ w, c.Sat pubIo w → Spec w)
    (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) : Spec (liftW c w) :=
  hspec _ (liftKeccak_sound c c' h pubIo w hs)

/-- `liftKeccak c` together with, for each of its words, the word of `c` it is
(`liftKeccakWith_complete`: a witness of `c` restricted to those words satisfies it). -/
def liftKeccakWith (c : SlabCircuit) : Option (Circuit × Array Nat) :=
  (liftFast (slotBases c) c).bind fun c1 => c1.compact.map fun c2 => (c2, c1.keep)

theorem liftKeccakWith_fst (c : SlabCircuit) (c' : Circuit) (k : Array Nat)
    (h : liftKeccakWith c = some (c', k)) : liftKeccak c = some c' := by
  unfold liftKeccakWith at h
  unfold liftKeccak
  cases hl : liftFast (slotBases c) c with
  | none => simp [hl] at h
  | some c1 =>
    rw [hl] at h
    cases hc : c1.compact with
    | none => simp [hc] at h
    | some c2 =>
      simp only [Option.bind_some, hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      simp [hc, h.1]

/-- **The pass is complete.** A satisfying witness of the row circuit, restricted by the map
`liftKeccakWith` returns, satisfies the circuit with calls. -/
theorem liftKeccakWith_complete (c : SlabCircuit) (c' : Circuit) (k : Array Nat)
    (h : liftKeccakWith c = some (c', k)) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (hs : c.Sat pubIo w) : c'.Sat pubIo fun j => w (k.getD j 0) := by
  unfold liftKeccakWith at h
  cases hl0 : liftFast (slotBases c) c with
  | none => simp [hl0] at h
  | some c1 =>
    rw [hl0] at h
    have hl := liftFast_eq hl0
    cases hc : c1.compact with
    | none => simp [hc] at h
    | some c2 =>
      simp only [Option.bind_some, hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact compact_complete c1 c2 hc pubIo w (lift_complete gadget (slotBases c) c c1 hl pubIo w hs)

/-- Every call block of a lifted circuit is the Keccak-f coprocessor. -/
theorem liftKeccak_co (c : SlabCircuit) (c' : Circuit) (h : liftKeccak c = some c') :
    ∀ b ∈ c'.calls, b.co = keccakFCo := by
  unfold liftKeccak at h
  cases hl0 : liftFast (slotBases c) c with
  | none => simp [hl0] at h
  | some c1 =>
    rw [hl0] at h
    have hl := liftFast_eq hl0
    intro b hb
    obtain ⟨b0, hb0, hco⟩ := compact_calls_co c1 c' h b hb
    rw [hco, lift_calls_co gadget (slotBases c) c c1 hl b0 hb0]

/-! ## Running a lifted circuit -/

/-- Every call block of a lifted circuit runs `keccakFRun` (`Dsig.Compiler.SlabRunKeccak.keccakFns`). -/
theorem fns_ok (c : SlabCircuit) (c' : Circuit) (h : liftKeccak c = some c') : FnOk c' keccakFns :=
  keccakFns_ok c' (liftKeccak_co c c' h)

/-- **Running a lifted circuit's definitions gives its witness**: for every satisfying witness `w`,
the run from the input words of `w` is `w` on every word of the circuit. Who discharges `hok`:
the emitter, which writes the definitions only when `Circuit.runOk` accepts them. -/
theorem liftKeccak_run_eq (c : SlabCircuit) (c' : Circuit) (h : liftKeccak c = some c')
    (inputs : List Nat) (ds : List Def) (hok : c'.runOk keccakFns inputs ds = true)
    (pubIo : List (BitVec 64)) (w w0 : Nat → BitVec 64) (hs : c'.Sat pubIo w)
    (hw0 : ∀ i ∈ inputs, w0 i = w i) : ∀ k, k < c'.base.numWords → c'.run keccakFns ds w0 k = w k :=
  Circuit.run_eq c' keccakFns (fns_ok c c' h) inputs ds hok pubIo w w0 hs hw0

/-! ## The lifted circuit as a piece -/

theorem liftKeccak_embedOk (c : SlabCircuit) (c' : Circuit) (h : liftKeccak c = some c')
    (hc0 : embedOk ⟨c, []⟩ = true) : embedOk c' = true := by
  unfold liftKeccak at h
  cases hl0 : liftFast (slotBases c) c with
  | none => simp [hl0] at h
  | some c1 =>
    rw [hl0] at h
    have hl := liftFast_eq hl0
    exact compact_embedOk c1 c' h (lift_embedOk gadget (slotBases c) c c1 hl hc0)

/-- **A theorem about a row circuit holds of its lifted form as a piece**
(`Dsig.Compiler.SlabCall.Circuit.toPiece`): of every table whose segment satisfies the piece's
word rows, whose calls are Keccak-f (`Circuit.registry`: the name `keccak-f1600` enforces
`keccakFCo.Rel`) and whose statement words `x` are the published ones. Who discharges `h`: the
emitter, which writes the piece of `c'` only when `liftKeccak` returns it; `hc0`: the row
circuit has no multiplication rows, lookup reads or blocks (`rfl` for a `SlabM.build`); `hc` is
the soundness of the prover that runs `keccak-f1600`. -/
theorem liftKeccak_piece (c : SlabCircuit) (c' : Circuit) (h : liftKeccak c = some c')
    (hc0 : embedOk ⟨c, []⟩ = true) (v : Nat)
    (seg : Nat → Dsig.Sheetpan.Seg) (x : Nat → UInt64) (Spec : Prop)
    (hspec : ∀ w, c.Sat ((List.range c'.base.pubIoWords.length).map fun k => (x k).toBitVec) w → Spec)
    (hw : (c'.toPiece v).WordsHold slabOps seg) (hc : (c'.toPiece v).Called c'.registry seg)
    (hp : (c'.toPiece v).Published seg x) : Spec :=
  toPiece_carries c' v (liftKeccak_embedOk c c' h hc0) c'.registry
    (agrees_registry c' fun b hb b' hb' _ _ => by
      rw [liftKeccak_co c c' h b hb, liftKeccak_co c c' h b' hb'])
    seg x Spec (fun w hs => liftKeccak_carries c c' h _ Spec hspec w hs) hw hc hp

#assert_std_axioms gadget liftKeccak_carries liftKeccakWith_complete liftKeccak_run_eq
  liftKeccak_piece

end PanZk.Keccak.KeccakCall
