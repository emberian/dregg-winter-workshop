-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3ExitDummy
import Dreggference.Evm.P3MaskClosed

/-!
# The ExitP regular rounds in closed form

The round gates of the ports below 22 sit in whole 32-word cells:
`P3ExitGraph.state p r` holds state `r` of port `p`, chi gate `j` is
`32 · state p r + j`, and its successor is the cell of state `r + 1`
(`exitCells`). `P3RoundClosed` evaluates such a placement, so:

* `regularConst_closed`: `regularConst` is `krConstClosed exitCells` at
  the gate point's bit, lane (`u[6:11]`) and cell (`u[11:20]`) coordinates;
* `regularMatrix_closed`: `regularMatrix` is `krMatrixClosed exitCells` at
  those and the table point's bit, lane and cell coordinates.

Both hold for every statement and point; nothing about the concrete graph is
assumed. `regularConst` and `regularMatrix` are the round gates outside the
two dummy ports, which the extra kernel covers (`P3ExitDummy`).
`exit_close_closed` assembles the closing values: the regular rounds' closed
forms, the kernel's and the ordinary tape's registers, and the masks' closed
form (`P3MaskClosed.exitMaskMatrix_closed`).
-/
namespace Dreggference.Evm.P3ExitTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabKeccak
open Dreggference.Evm.P3OrdinaryTape Dreggference.Evm.P3ExitGraph
open Dreggference.Evm.NativePaymentSound
open Dreggference.Evm.P3ExitProgram (system rowAt rowAt_mem rowAt_fits lane_lt lane_inj mem_roundList
  roundList_nodup)

/-- The cells of the rounds of ports below 22: state, successor state and
round constant. -/
def exitCells : List (Nat × Nat × BitVec 64) :=
  (roundList.filter fun x => x.1 < 22).map fun x => (state x.1 x.2, state x.1 (x.2 + 1), rcAt x.1 x.2)

theorem lane_dense {p : Nat} (hp : p < 22) (r j : Nat) : lane p r j = 32 * state p r + j := by
  unfold lane
  rw [if_pos hp]

theorem mem_exitCells {x : Nat × Nat × BitVec 64} (h : x ∈ exitCells) :
    ∃ p r, p < 22 ∧ r < roundsOf p ∧ x = (state p r, state p (r + 1), rcAt p r) := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  obtain ⟨hy, hp⟩ := List.mem_filter.1 hy
  exact ⟨y.1, y.2, by simpa using hp, (mem_roundList hy).2, rfl⟩

theorem roundRow_keccak {p : Nat} (hp : p < 22) (r j : Nat) :
    KeccakRow (state p r) (state p (r + 1)) (rcAt p r) j (roundRow p r j) := by
  have sh : ∀ i, (bAt (lane p r) i).terms = shiftTerms (32 * state p r) (bLin 0 i).terms := by
    intro i
    show ((bLin 0 i).terms.map fun t => (lane p r t.1, t.2)) = _
    unfold shiftTerms
    exact List.map_congr_left fun t _ => by rw [lane_dense hp]
  refine ⟨?_, ?_, ?_, sh _, sh _, ?_⟩
  · show 0#64 ^^^ BitVec.allOnes 64 = _
    exact BitVec.zero_xor
  · rfl
  · show (0#64 ^^^ 0#64) ^^^ (if j = 0 then rcAt p r else 0#64) = _
    rw [BitVec.xor_zero, BitVec.zero_xor]
  · show ([(lane p (r + 1) j, SlabShiftOp.id)] ++ (bAt (lane p r) j).terms) ++ [] |>.Perm _
    rw [List.append_nil, sh, lane_dense hp]
    exact List.perm_append_comm

theorem exitCells_gates {n : Nat} (h : n ∈ krGates exitCells) :
    ∃ p r j, p < 22 ∧ r < roundsOf p ∧ j < 25 ∧ n = lane p r j := by
  obtain ⟨x, hx, j, hj, rfl⟩ := krGates_mem h
  obtain ⟨p, r, hp, hr, rfl⟩ := mem_exitCells hx
  exact ⟨p, r, j, hp, hr, hj, (lane_dense hp r j).symm⟩

theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      flatMap_congr' fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem exitCells_nodup : (krGates exitCells).Nodup := by
  have e : krGates exitCells = (roundList.filter fun x => x.1 < 22).flatMap
      fun x => (List.range 25).map (lane x.1 x.2) := by
    unfold krGates exitCells
    rw [List.flatMap_map]
    refine flatMap_congr' fun x hx => List.map_congr_left fun j _ => ?_
    exact (lane_dense (by simpa using (List.mem_filter.1 hx).2) _ _).symm
  rw [e, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨hp, hr⟩ := mem_roundList (List.mem_filter.1 hx).1
    rw [List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp_of_mem fun ha hb h e =>
      h (lane_inj hp hr (List.mem_range.1 ha) hp hr (List.mem_range.1 hb) e).2.2
  · refine (List.nodup_iff_pairwise_ne.1 (roundList_nodup.filter _)).imp_of_mem
      fun hx hy h a ha b hb e => h ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hb
    obtain ⟨hp, hr⟩ := mem_roundList (List.mem_filter.1 hx).1
    obtain ⟨hp', hr'⟩ := mem_roundList (List.mem_filter.1 hy).1
    obtain ⟨e1, e2, -⟩ := lane_inj hp hr (List.mem_range.1 hj) hp' hr' (List.mem_range.1 hj') e
    exact Prod.ext e1 e2

/-- The gates the regular round evaluator covers: round gates outside the
dummy ports. -/
def regularGate (n : Nat) : Prop := n < ordinaryAt ∧ n ∉ dummyGates

instance (n : Nat) : Decidable (regularGate n) := inferInstanceAs (Decidable (_ ∧ _))

theorem dense_not_dummy {p r j : Nat} (hp : p < 22) (hr : r < roundsOf p) (hj : j < 25) :
    lane p r j ∉ dummyGates := by
  intro h
  obtain ⟨k, hk, e⟩ := List.mem_map.1 h
  have hk := List.mem_range.1 hk
  have := lane_inj (p := 22 + k / 600) (r := k % 24) (j := k / 24 % 25) (by omega)
    (by rw [roundsOf_dummy _ (by omega)]; omega) (by omega) (by omega) hr hj e
  omega

theorem exitCells_placed (k : Nat → BitVec 64) : Placed exitCells (rowAt k) regularGate where
  rows x hx j hj := by
    obtain ⟨p, r, hp, hr, rfl⟩ := mem_exitCells hx
    have hg : (lane p r j, roundRow p r j) ∈ gates k := by
      refine List.mem_append_left _ (List.mem_flatMap.2 ⟨(p, r), ?_, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)
      unfold roundList
      refine List.mem_flatMap.2 ⟨p, ?_, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩
      simp only [List.mem_append, List.mem_cons, List.mem_range, List.not_mem_nil, or_false]
      omega
    have e := (rowAt_mem hg).1
    rw [lane_dense hp] at e
    rw [e]
    exact roundRow_keccak hp r j
  sel n h := by
    obtain ⟨p, r, j, hp, hr, hj, rfl⟩ := exitCells_gates h
    exact ⟨lane_lt (by omega) hr hj, dense_not_dummy hp hr hj⟩
  blank n h hn := by
    unfold rowAt
    split
    · rename_i x hx
      have hm := List.mem_of_find?_eq_some hx
      have he : x.1 = n := by simpa using List.find?_some hx
      exfalso
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨y, hy, hm⟩ := List.mem_flatMap.1 hm
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
        obtain ⟨hp, hr⟩ := mem_roundList hy
        have hj := List.mem_range.1 hj
        by_cases d : y.1 < 22
        · refine hn ?_
          rw [← he]
          refine List.mem_flatMap.2 ⟨(state y.1 y.2, state y.1 (y.2 + 1), rcAt y.1 y.2), ?_, ?_⟩
          · exact List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, by simpa using d⟩, rfl⟩
          · exact List.mem_map.2 ⟨j, List.mem_range.2 hj, (lane_dense d _ _).symm⟩
        · refine h.2 ?_
          rw [← he]
          have hq : y.1 - 22 < 2 := by omega
          have hr' : y.2 < 24 := by
            have := roundsOf_dummy (y.1 - 22) hq
            rw [show 22 + (y.1 - 22) = y.1 by omega] at this
            omega
          refine List.mem_map.2 ⟨y.2 + 24 * (j + 25 * (y.1 - 22)), List.mem_range.2 (by omega), ?_⟩
          rw [dummyGate_split _ _ _ hq hj hr', show 22 + (y.1 - 22) = y.1 by omega]
      · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hm
        have := h.1
        simp only at he
        omega
    · rfl
  nodup := exitCells_nodup

variable {R : Type} [LawfulIntegralDomain R]

omit [LawfulIntegralDomain R] in
theorem cell_split (u : List R) (hu : u.length = 20) : u = u.take 6 ++ ((u.drop 6).take 5 ++ u.drop 11) := by
  match u, hu with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem exitCells_lt : ∀ n ∈ krGates exitCells, n < 2 ^ 14 := by
  intro n h
  obtain ⟨p, r, j, hp, hr, hj, rfl⟩ := exitCells_gates h
  exact Nat.lt_trans (lane_lt (by omega) hr hj) (by decide)

theorem regular_bit (i : Nat) : (¬ exitBit i ∧ ¬ dummyBit i) ↔ regularGate (i / 64) := by
  unfold exitBit dummyBit regularGate
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

/-- **The regular rounds' constant in closed form**, for every statement and
gate point. -/
theorem regularConst_closed (two : ∀ x : R, add x x = zero) (pub : List (BitVec 64)) (u : List R) (g : R)
    (hu : u.length = 20) :
    regularConst pub u g = krConstClosed exitCells (u.take 6) ((u.drop 6).take 5) (u.drop 11) g := by
  have e : (fun i => if ¬ exitBit i ∧ ¬ dummyBit i then exitC pub g i else (zero : R)) =
      fun i => if regularGate (i / 64) then KC g (rowAt (projections pub) (i / 64)) (i % 64) else zero := by
    funext i
    by_cases h : regularGate (i / 64)
    · rw [if_pos ((regular_bit i).2 h), if_pos h]; rfl
    · rw [if_neg (fun h' => h ((regular_bit i).1 h')), if_neg h]
  unfold regularConst
  rw [e]
  conv => lhs; rw [cell_split u hu]
  exact krConst_closed two (exitCells_placed _) _ _ _ (by simp [hu]) (by simp [hu])
    (fun n h => by simpa [hu] using exitCells_lt n h) g

/-- **The regular rounds' matrix reading in closed form**, for every
statement, gate point and table point. -/
theorem regularMatrix_closed (two : ∀ x : R, add x x = zero) (pub : List (BitVec 64)) (u v : List R) (g : R)
    (hu : u.length = 20) (hv : v.length = 20) :
    regularMatrix pub u g v = krMatrixClosed exitCells (u.take 6) (v.take 6) ((u.drop 6).take 5) (u.drop 11)
      ((v.drop 6).take 5) (v.drop 11) g := by
  have e : (fun w => mle (fun i => if ¬ exitBit i ∧ ¬ dummyBit i then exitL pub g i w else (zero : R)) u) =
      fun w => mle (fun i => if regularGate (i / 64) then
        rowL g (rowAt (projections pub) (i / 64)) (i % 64) w else zero) u := by
    funext w
    congr 1
    funext i
    by_cases h : regularGate (i / 64)
    · rw [if_pos ((regular_bit i).2 h), if_pos h]; rfl
    · rw [if_neg (fun h' => h ((regular_bit i).1 h')), if_neg h]
  show mle (fun w => mle (fun i => if ¬ exitBit i ∧ ¬ dummyBit i then exitL pub g i w else zero) u) v = _
  rw [e]
  conv => lhs; rw [cell_split u hu, cell_split v hv]
  exact krMatrix_closed two (exitCells_placed _) _ _ _ _ _ _ (by simp [hu]) (by simp [hv]) (by simp [hu])
    (by simp [hv]) (fun n h => by simpa [hu] using exitCells_lt n h)
    (fun n _ l hl x hx => by
      have f := rowAt_fits (projections pub) n
      have : x.1 < 16384 := by
        simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact f.1 x hx
        · exact f.2.1 x hx
        · exact f.2.2 x hx
      simpa [hv] using this) g

/-- **The ExitP closing values in closed form.** For the ExitP program of a
statement, in every integral domain of characteristic two, the constant the
verifier's last check uses is the regular rounds' closed form, plus the extra
kernel's register `offset`, plus the ordinary tape's constant register; the
extension of the weights at the logical point is the regular rounds' closed
form, plus the kernel's register `linearAt`, plus the ordinary tape's matrix
register, plus the masks' closed form (`P3MaskClosed.maskClosed`, 20 rounds,
masks from word 15872). What the closing check still needs is that each
evaluator computes these closed forms and runs the two tapes. `reg` is
evaluated by `kernelTight` on every build. -/
theorem exit_close_closed (two : ∀ x : R, add x x = zero) (reg : regular = true)
    (basis : Nat → R) (u v : List R) (g e s : R) (pub : List (BitVec 64)) (hu : u.length = 20)
    (hv : v.length = 20) :
    (system basis pub).program.constant u g e =
        add (add (krConstClosed exitCells (u.take 6) ((u.drop 6).take 5) (u.drop 11) g)
            (den kernelInputs kernelOps (kernelRegs u v g) kernel.offset))
          (den exitp.inputCount (program exitp).ops (exitInputs u v g pub) (program exitp).constant) ∧
      mle (dup ((system basis pub).program.weight u g e)).tab (s :: v) =
        add (add (add (krMatrixClosed exitCells (u.take 6) (v.take 6) ((u.drop 6).take 5) (u.drop 11)
              ((v.drop 6).take 5) (v.drop 11) g)
            (den kernelInputs kernelOps (kernelRegs u v g) kernel.linearAt))
          (den exitp.inputCount (program exitp).ops (exitInputs u v g pub) (program exitp).matrix))
          (P3MaskClosed.maskClosed basis maskAt 20 u g e (v.take 6) (v.drop 6)) := by
  rw [← regularConst_closed two pub u g hu, ← regularMatrix_closed two pub u v g hu hv,
    ← P3MaskClosed.exitMaskMatrix_closed two basis u v g e hu hv]
  exact exit_close_kernel two reg basis u v g e s pub hu hv

end Dreggference.Evm.P3ExitTape

open Dreggference.Evm.P3ExitTape in
#assert_std_axioms roundRow_keccak exitCells_nodup exitCells_placed regularConst_closed regularMatrix_closed
  exit_close_closed
