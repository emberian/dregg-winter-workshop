import Dsig.Sheetpan.Leaves
import Dsig.Sheetpan.PathsSound

/-!
# `Dsig.Sheetpan.LeavesSound`: what the leaf rows say of each Keccak instance

`leaves_sound`: on every table that satisfies `Leaves.leaves t`, block `c` of
draw `q` in stage `st` is the previous output (zero before the first block)
XOR the next words of the draw's fiber, and in the last block the address, the
domain byte and the padding bit. `PanZk.Zkvm.CycleLeaves` reads it as
`BinPcsVerify.hashLeaf`.
-/

namespace Dsig.Sheetpan.LeavesSound

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers Dsig.Sheetpan.Leaves
open Dsig.Sheetpan.FibersSound (Shifts bySched_eval word_holds)
open Dsig.Sheetpan.PathsSound (lits_mem wrow_sum)
open Dsig.Sheetpan.Forest (P)

set_option autoImplicit false

/-- The row of block `c` of draw `q` in stage `st`. -/
def row (s : Sched) (draws base st c q : Nat) : Nat := base + (blocksBefore s st + c) * draws + q

/-- What the route adds to word `w` of the last block. -/
def pad (s : Sched) (st : Nat) (place : UInt64) (w : Nat) : UInt64 :=
  if w = width s st % rate then UInt64.ofNat (st * 2 ^ 56) ^^^ place
  else if w = width s st % rate + 1 then 0x1a else if w + 1 = rate then 0x8000000000000000 else 0

/-- What the rows say, by draw and tree. `F` is the fiber segment. -/
structure LeafRows (s : Sched) (draws inst base stride : Nat) (R F W : Seg) (q st : Nat) : Prop where
  first : ∀ j, j < rate → W (32 * row s draws base st 0 q + j) = F (q * 2 ^ stride + payload st j)
  zero : ∀ j, j < 8 → W (32 * row s draws base st 0 q + (rate + j)) = 0
  capacity : ∀ c, c + 1 < blocks s st → ∀ j, j < 8 →
    W (32 * row s draws base st (c + 1) q + (rate + j)) = W (32 * (inst + row s draws base st c q) + (rate + j))
  absorb : ∀ c, c + 1 < blocks s st → ∀ j, j < rate → rate * (c + 1) + j < width s st →
    W (32 * row s draws base st (c + 1) q + j) =
      W (32 * (inst + row s draws base st c q) + j) ^^^ F (q * 2 ^ stride + payload st (rate * (c + 1) + j))
  finish : ∀ j, width s st % rate ≤ j → j < rate →
    W (32 * row s draws base st (blocks s st - 1) q + j) =
      W (32 * (inst + row s draws base st (blocks s st - 2) q) + j) ^^^ pad s st (R (q * 32 + (1 + st))) j

theorem lits3_mem {ps : List Nat} {xs : List (Nat × Nat × Nat)} {a : Nat × Nat × Nat} (h : a ∈ xs) :
    a ∈ (lits3 xs).eval tripleInst ps [] := by
  rw [lits3, eval_ofList, List.map_map]
  exact List.mem_map.2 ⟨a, h, rfl⟩

theorem leaves_sound {ops : Nat → UInt64 → UInt64} (hops : Shifts ops) {seg : Nat → Seg} {s : Sched}
    {t draws inst base stride sel : Nat} (ht : t = 1 ∨ t = 3) (h2 : sel < 2) (hs : s = .of sel)
    (hw : ((leaves t).piece [draws, inst, base, stride, sel]).WordsHold ops seg)
    (hl : ((leaves t).piece [draws, inst, base, stride, sel]).Linked seg)
    (h3 : ((leaves t).piece [draws, inst, base, stride, sel]).Tripled seg)
    (q : Nat) (hq : q < draws) (st : Nat) (hst : st < t) :
    LeafRows s draws inst base stride (seg 0) (seg 1) (seg 2) q st := by
  subst hs
  generalize hs : Sched.of sel = s at *
  have hst3 : st < 3 := by rcases ht with rfl | rfl <;> omega
  generalize hps : [draws, inst, base, stride, sel] = ps at *
  have hp : ((leaves t).piece ps).items = (leafItems s t).map (TItem.inst ps []) := by
    have e : (P 4).eval ps [] = sel := by subst hps; rfl
    subst hs
    simp only [leaves, Tmpl.piece]
    rw [bySched_eval _ _ _ _ _ (by rw [e]; exact h2), e, eval_ofList]
  have e0 : (P 0).eval ps [] = draws := by subst hps; rfl
  have e1 : (P 1).eval ps [] = inst := by subst hps; rfl
  have e2 : (P 2).eval ps [] = base := by subst hps; rfl
  have e3 : (P 3).eval ps [] = stride := by subst hps; rfl
  have eb : ∀ c, (blockAt s st c).eval ps [] = base + (blocksBefore s st + c) * draws := fun c => by
    show (P 2).eval ps [] + _ * (P 0).eval ps [] = _; rw [e2, e0]; rfl
  have mem : ∀ i ∈ stageItems s st, i.inst ps [] ∈ ((leaves t).piece ps).items := fun i hi => by
    rw [hp]; exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_flatMap.2 ⟨st, List.mem_range.2 hst, hi⟩))
  have link : ∀ k, .link k ∈ stageItems s st → (k.inst ps []).Holds seg := fun k hk =>
    hl _ (List.mem_filterMap.2 ⟨.link (k.inst ps []), mem _ hk, rfl⟩)
  have triple : ∀ k, .triple k ∈ stageItems s st → (k.inst ps []).Holds seg := fun k hk =>
    h3 _ (List.mem_filterMap.2 ⟨.triple (k.inst ps []), mem _ hk, rfl⟩)
  have hpad := word_holds hp hw (List.mem_append_right _ (List.mem_cons_self ..))
  have const : ∀ w c, constRow w c ∈ padRows t → seg 0 (q * 32 + w) = UInt64.ofNat c := by
    intro w c hmem
    have r := wrow_sum (l := q) (hpad _ (mem_ofList _ _ _ hmem)) (Nat.zero_le _)
      (by show q < 0 + (P 0).eval ps []; rw [e0]; omega)
    have r : 0 &&& (0 ^^^ 0) = UInt64.ofNat c ^^^ ops 0 (seg 0 (q * 2 ^ 5 + w)) := r
    rw [hops.id, UInt64.zero_and] at r
    exact (UInt64.xor_eq_zero_iff.1 r.symm).symm
  have address : seg 0 (q * 32 + addressAt st) = UInt64.ofNat (st * 2 ^ 56) ^^^ seg 0 (q * 32 + (1 + st)) := by
    have r := wrow_sum (l := q) (hpad _ (mem_ofList _ _ _ (List.mem_append_right _
      (List.mem_map_of_mem (f := Leaves.addressRow) (List.mem_range.2 hst))))) (Nat.zero_le _)
      (by show q < 0 + (P 0).eval ps []; rw [e0]; omega)
    have r : 0 &&& (0 ^^^ 0) = (UInt64.ofNat (st * 2 ^ 56) ^^^ ops 0 (seg 0 (q * 2 ^ 5 + (1 + st)))) ^^^
      ops 0 (seg 0 (q * 2 ^ 5 + addressAt st)) := r
    rw [hops.id, hops.id, UInt64.zero_and] at r
    exact (UInt64.xor_eq_zero_iff.1 r.symm).symm
  have lt : q < (P 0).eval ps [] := by rw [e0]; exact hq
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun c hc j hj => ?_, fun c hc j hj hw' => ?_, fun j h1 h4 => ?_⟩
  · have := link (firstLink s st) (by simp [stageItems]) q lt (payload st j, j)
      (lits_mem (List.mem_map_of_mem (f := fun w => (payload st w, w)) (List.mem_range.2 hj)))
    have : seg 1 (0 + q * 2 ^ (P 3).eval ps [] + payload st j) = seg 2 (32 * (blockAt s st 0).eval ps [] + q * 2 ^ 5 + j) := this
    rw [eb, e3, Nat.zero_add] at this
    rw [this, row]; congr 1; omega
  · have := link (zeroLink s st) (by simp [stageItems]) q lt (zeroAt, rate + j)
      (lits_mem (List.mem_map_of_mem (f := fun w => (zeroAt, rate + w)) (List.mem_range.2 hj)))
    have : seg 0 (0 + q * 2 ^ 5 + zeroAt) = seg 2 (32 * (blockAt s st 0).eval ps [] + q * 2 ^ 5 + (rate + j)) := this
    rw [eb, Nat.zero_add, show 2 ^ 5 = 32 from rfl, const zeroAt 0 (by simp [padRows])] at this
    rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, this, row]; congr 1; omega
  · have room : c * draws + q < (blocks s st - 1) * draws := by
      calc c * draws + q < (c + 1) * draws := by rw [Nat.add_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have := link (capacityLink s st) (by simp [stageItems]) (c * draws + q)
      (by show _ < (blocks s st - 1) * (P 0).eval ps []; rw [e0]; exact room) (rate + j, rate + j)
      (lits_mem (List.mem_map_of_mem (f := fun w => (rate + w, rate + w)) (List.mem_range.2 hj)))
    have : seg 2 (32 * ((P 1).eval ps [] + (blockAt s st 0).eval ps []) + (c * draws + q) * 2 ^ 5 + (rate + j)) =
      seg 2 (32 * (blockAt s st 1).eval ps [] + (c * draws + q) * 2 ^ 5 + (rate + j)) := this
    rw [eb, eb, e1] at this
    have m1 : (blocksBefore s st + (c + 1)) * draws = (blocksBefore s st + 1) * draws + c * draws := by
      rw [← Nat.add_mul]; congr 1; omega
    have m0 : (blocksBefore s st + c) * draws = (blocksBefore s st + 0) * draws + c * draws := by
      rw [← Nat.add_mul]; congr 1
    simp only [row, m0, m1]
    rw [show 32 * (base + ((blocksBefore s st + 1) * draws + c * draws) + q) + (rate + j) =
        32 * (base + (blocksBefore s st + 1) * draws) + (c * draws + q) * 2 ^ 5 + (rate + j) by omega, ← this]
    congr 1; omega
  · have := triple (absorb s st c) (by
        simp only [stageItems, List.mem_append, List.mem_map, List.mem_range]
        exact .inl (.inr ⟨c, by omega, rfl⟩)) q lt (j, payload st (rate * (c + 1) + j), j)
      (lits3_mem (List.mem_map_of_mem (f := fun w => (w, payload st (rate * (c + 1) + w), w)) (List.mem_range.2 (by omega))))
    have : seg 2 (32 * ((P 1).eval ps [] + (blockAt s st c).eval ps []) + q * 2 ^ 5 + j) ^^^
        seg 1 (0 + q * 2 ^ (P 3).eval ps [] + payload st (rate * (c + 1) + j)) =
      seg 2 (32 * (blockAt s st (c + 1)).eval ps [] + q * 2 ^ 5 + j) := this
    rw [eb, eb, e1, e3, Nat.zero_add] at this
    simp only [row]
    rw [show 32 * (base + (blocksBefore s st + (c + 1)) * draws + q) + j =
        32 * (base + (blocksBefore s st + (c + 1)) * draws) + q * 2 ^ 5 + j by omega, ← this]
    congr 2; omega
  · have := triple (finish s st) (by simp [stageItems]) q lt (j, padAt s st j, j)
      (lits3_mem (List.mem_map.2 ⟨j - width s st % rate, List.mem_range.2 (by omega), by
        rw [show width s st % rate + (j - width s st % rate) = j by omega]⟩))
    have : seg 2 (32 * ((P 1).eval ps [] + (blockAt s st (blocks s st - 2)).eval ps []) + q * 2 ^ 5 + j) ^^^
        seg 0 (0 + q * 2 ^ 5 + padAt s st j) =
      seg 2 (32 * (blockAt s st (blocks s st - 1)).eval ps [] + q * 2 ^ 5 + j) := this
    rw [eb, eb, e1, Nat.zero_add, show q * 2 ^ 5 = q * 32 from rfl] at this
    have hpv : seg 0 (q * 32 + padAt s st j) = pad s st (seg 0 (q * 32 + (1 + st))) j := by
      simp only [padAt, pad]
      split
      · exact address
      · split
        · exact const domainAt 0x1a (by simp [padRows])
        · split
          · exact const topAt (2 ^ 63) (by simp [padRows])
          · exact const zeroAt 0 (by simp [padRows])
    rw [hpv] at this
    simp only [row]
    rw [show 32 * (base + (blocksBefore s st + (blocks s st - 1)) * draws + q) + j =
        32 * (base + (blocksBefore s st + (blocks s st - 1)) * draws) + q * 32 + j by omega, ← this]
    congr 2; omega

#assert_std_axioms leaves_sound

end Dsig.Sheetpan.LeavesSound
