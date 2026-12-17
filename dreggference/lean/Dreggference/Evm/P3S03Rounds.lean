-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3RoundClosed
import Dreggference.Evm.P3OrdinarySound
import Dreggference.Evm.P3MaskClosed

/-!
# The S03 round gates in closed form

S03 places round `t` of port `p` (48 ports, rounds `firstRound p ..< 24`) in
cell `32 p + t`, its successor in cell `32 p + t + 1` (`s03Cells`), so
`P3RoundClosed` evaluates its round gates, the gates below `64 · start`:

* `roundConst_closed`: `roundConst` is `krConstClosed s03Cells` at the gate
  point's bit, lane (`u[6:11]`) and cell (`u[11:22]`: round, then port)
  coordinates;
* `roundMatrix_closed`: `roundMatrix` at a 22-coordinate table point is
  `krMatrixClosed s03Cells`.

Both hold for every statement and point, with no hypothesis.
`close_closed` assembles the closing values: the round gates' closed forms,
the ordinary tape's two registers (`P3OrdinarySound.close_values`) and the
masks' closed form (`P3MaskClosed.maskMatrix_closed`).
-/
namespace Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabKeccak
open Dreggference.Evm.P3S03Graph
open Dreggference.Evm.P3S03Program (rowAt rowAt_round ports)
open PanZk.Keccak.Keccak256Slab (rcF)

/-- The cells of S03's rounds: cell, successor cell and round constant. -/
def s03Cells : List (Nat × Nat × BitVec 64) :=
  (List.range 48).flatMap fun p =>
    (List.range' (firstRound p) (24 - firstRound p)).map fun t => (32 * p + t, 32 * p + t + 1, rcF t)

theorem bLin_const (b i : Nat) : (bLin b i).constWord = 0#64 := by
  simp [bLin, thetaLin, SlabLin.xor, SlabLin.shift, colLin]

theorem s03Row_keccak (c : Nat) (rc : BitVec 64) (j : Nat) :
    KeccakRow c (c + 1) rc j (roundRow (32 * c) rc j) := by
  refine ⟨?_, bLin_const _ _, ?_, bLin_shift _ _, bLin_shift _ _, ?_⟩
  · show (bLin _ _).constWord ^^^ BitVec.allOnes 64 = _
    rw [bLin_const, BitVec.zero_xor]
  · show ((bLin _ _).constWord ^^^ 0#64) ^^^ (if j = 0 then rc else 0#64) = _
    rw [bLin_const, BitVec.xor_zero, BitVec.zero_xor]
  · show ((bLin (32 * c) j).terms ++ [(32 * c + 32 + j, SlabShiftOp.id)]) ++ [] |>.Perm _
    rw [List.append_nil, bLin_shift, show 32 * c + 32 + j = 32 * (c + 1) + j by omega]
    rfl

theorem mem_s03Cells {x : Nat × Nat × BitVec 64} :
    x ∈ s03Cells ↔ ∃ p t, p < 48 ∧ firstRound p ≤ t ∧ t < 24 ∧ x = (32 * p + t, 32 * p + t + 1, rcF t) := by
  unfold s03Cells
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    have ht := List.mem_range'_1.1 ht
    exact ⟨p, t, List.mem_range.1 hp, ht.1, by omega, rfl⟩
  · rintro ⟨p, t, hp, t0, t1, rfl⟩
    exact List.mem_flatMap.2 ⟨p, List.mem_range.2 hp, List.mem_map.2 ⟨t, List.mem_range'_1.2 ⟨t0, by omega⟩, rfl⟩⟩

theorem s03Gates_mem {n : Nat} : n ∈ krGates s03Cells ↔
    n < start ∧ firstRound (n / 1024) ≤ n % 1024 / 32 ∧ n % 1024 / 32 < 24 ∧ n % 32 < 25 := by
  constructor
  · intro h
    obtain ⟨x, hx, j, hj, rfl⟩ := krGates_mem h
    obtain ⟨p, t, hp, t0, t1, rfl⟩ := mem_s03Cells.1 hx
    have e1 : (32 * (32 * p + t) + j) / 1024 = p := by omega
    have e2 : (32 * (32 * p + t) + j) % 1024 / 32 = t := by omega
    rw [e1, e2]
    exact ⟨show _ < 49152 by omega, t0, t1, by omega⟩
  · rintro ⟨h0, t0, t1, hj⟩
    refine List.mem_flatMap.2 ⟨_, mem_s03Cells.2 ⟨n / 1024, n % 1024 / 32, ?_, t0, t1, rfl⟩,
      List.mem_map.2 ⟨n % 32, List.mem_range.2 hj, ?_⟩⟩
    · have : n < 49152 := h0
      omega
    · show 32 * (32 * (n / 1024) + n % 1024 / 32) + n % 32 = n
      omega

theorem s03Gates_sorted : (krGates s03Cells).Pairwise (· < ·) := by
  have hc : s03Cells.Pairwise fun a b => a.1 < b.1 := by
    unfold s03Cells
    rw [List.pairwise_flatMap]
    refine ⟨fun p _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_range' (s := firstRound p) (n := 24 - firstRound p)).imp_of_mem
        fun _ _ h => by show 32 * p + _ < 32 * p + _; omega
    · refine List.pairwise_lt_range.imp_of_mem fun _ _ h x hx y hy => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hy
      have := List.mem_range'_1.1 ht
      have := List.mem_range'_1.1 ht'
      show 32 * _ + t < 32 * _ + t'
      omega
  unfold krGates
  rw [List.pairwise_flatMap]
  refine ⟨fun x _ => ?_, hc.imp fun h a ha b hb => ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => by omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hb
    have := List.mem_range.1 hj
    omega

theorem s03Cells_placed (pub : List (BitVec 64)) : Placed s03Cells (rowAt pub) (· < start) where
  rows x hx j hj := by
    obtain ⟨p, t, hp, t0, t1, rfl⟩ := mem_s03Cells.1 hx
    have e := rowAt_round pub hp t0 t1 hj
    rw [show cell p t j = 32 * (32 * p + t) + j by unfold cell; omega,
      show cell p t 0 = 32 * (32 * p + t) by unfold cell; omega] at e
    rw [e]
    exact s03Row_keccak _ _ _
  sel n h := (s03Gates_mem.1 h).1
  blank n h hn := by
    unfold rowAt
    rw [if_pos h, if_neg fun c => hn (s03Gates_mem.2 ⟨h, c⟩)]
    rfl
  nodup := s03Gates_sorted.imp Nat.ne_of_lt

section Ring
variable {R : Type} [LawfulIntegralDomain R]

omit [LawfulIntegralDomain R] in
theorem cell_split22 (u : List R) (hu : u.length = 22) : u = u.take 6 ++ ((u.drop 6).take 5 ++ u.drop 11) := by
  match u, hu with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem s03Gates_lt : ∀ n ∈ krGates s03Cells, n < 2 ^ 16 := fun n h => by
  have := (s03Gates_mem.1 h).1
  exact Nat.lt_trans this (by decide)

/-- Every round row reads words below 2^16. -/
theorem s03_fit (pub : List (BitVec 64)) (n : Nat) (h : n < start) :
    ∀ l ∈ sides (rowAt pub n), ∀ x ∈ l.terms, x.1 < 2 ^ 16 := by
  intro l hl x hx
  by_cases hm : n ∈ krGates s03Cells
  · obtain ⟨y, hy, j, hj, rfl⟩ := krGates_mem hm
    obtain ⟨p, t, hp, t0, t1, rfl⟩ := mem_s03Cells.1 hy
    have hr := (s03Cells_placed pub).rows _ hy j hj
    simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hl
    have shl : ∀ ts : List (Nat × SlabShiftOp), (∀ t ∈ ts, t.1 < 32) →
        ∀ x ∈ shiftTerms (32 * (32 * p + t)) ts, x.1 < 2 ^ 16 := by
      intro ts hts x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := hts y hy
      show 32 * (32 * p + t) + y.1 < 65536
      omega
    rcases hl with rfl | rfl | rfl
    · rw [hr.a_terms] at hx; exact shl _ (krA_lt j) x hx
    · rw [hr.b_terms] at hx; exact shl _ (krB_lt j) x hx
    · rcases List.mem_append.1 (hr.c_terms.mem_iff.1 hx) with hx | hx
      · exact shl _ (krC_lt j) x hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        show 32 * (32 * p + t + 1) + j < 65536
        omega
  · rw [(s03Cells_placed pub).blank n h hm] at hl
    simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> cases hx

theorem round_bit (i : Nat) : ¬ ordinaryBit i ↔ i / 64 < start := by
  unfold ordinaryBit
  omega

/-- **The S03 round gates' constant in closed form**, for every statement
and gate point. -/
theorem roundConst_closed (two : ∀ x : R, add x x = zero) (pub : List (BitVec 64)) (u : List R) (g : R)
    (hu : u.length = 22) :
    roundConst pub u g = krConstClosed s03Cells (u.take 6) ((u.drop 6).take 5) (u.drop 11) g := by
  have e : roundConst pub u g =
      mle (fun i => if i / 64 < start then KC g (rowAt pub (i / 64)) (i % 64) else zero) u := by
    unfold roundConst
    congr 1
    funext i
    by_cases h : i / 64 < start
    · rw [if_pos ((round_bit i).2 h), if_pos h]; rfl
    · rw [if_neg (fun h' => h ((round_bit i).1 h')), if_neg h]
  rw [e]
  conv => lhs; rw [cell_split22 u hu]
  exact krConst_closed two (s03Cells_placed pub) _ _ _ (by simp [hu]) (by simp [hu])
    (fun n h => by simpa [hu] using s03Gates_lt n h) g

/-- **The S03 round gates' matrix reading in closed form**, for every
statement, gate point and 22-coordinate table point. -/
theorem roundMatrix_closed (two : ∀ x : R, add x x = zero) (pub : List (BitVec 64)) (u w : List R) (g : R)
    (hu : u.length = 22) (hw : w.length = 22) :
    roundMatrix pub u g w = krMatrixClosed s03Cells (u.take 6) (w.take 6) ((u.drop 6).take 5) (u.drop 11)
      ((w.drop 6).take 5) (w.drop 11) g := by
  have e : roundMatrix pub u g w = mle (fun j => mle (fun i => if i / 64 < start then
      rowL g (rowAt pub (i / 64)) (i % 64) j else zero) u) w := by
    unfold roundMatrix
    congr 1
    funext j
    unfold roundWeight
    congr 1
    funext i
    by_cases h : i / 64 < start
    · rw [if_pos ((round_bit i).2 h), if_pos h]; rfl
    · rw [if_neg (fun h' => h ((round_bit i).1 h')), if_neg h]
  rw [e]
  conv => lhs; rw [cell_split22 u hu, cell_split22 w hw]
  exact krMatrix_closed two (s03Cells_placed pub) _ _ _ _ _ _ (by simp [hu]) (by simp [hw]) (by simp [hu])
    (by simp [hw]) (fun n h => by simpa [hu] using s03Gates_lt n h)
    (fun n h l hl x hx => by simpa [hw] using s03_fit pub n h l hl x hx) g

/-- **The S03 closing values in closed form.** For the S03 program of a
statement, in every integral domain of characteristic two, the constant the
verifier's last check uses is the round gates' closed form plus the ordinary
tape's constant register, and the extension of the weights at the logical
point (share coordinate `v[22]` lowest) is the round gates' closed form, plus
the tape's matrix register, plus the masks' closed form
(`P3MaskClosed.maskClosed`, 22 rounds, masks from word 65024). What the
closing check still needs is that each evaluator computes these closed forms
and runs the tape. `lay` is evaluated by `P3S03Graph.fits` on every build. -/
theorem close_closed (two : ∀ x : R, add x x = zero) (lay : P3S03Program.Layout) (basis : Nat → R)
    (u v : List R) (g e : R) (pub : List (BitVec 64)) (hu : u.length = 22) (hv : v.length = 23) :
    (P3S03Program.system basis pub).program.constant u g e =
        add (krConstClosed s03Cells (u.take 6) ((u.drop 6).take 5) (u.drop 11) g)
          (den s03.inputCount (program s03).ops (inputs u v g pub) (program s03).constant) ∧
      mle (NativePaymentSound.dup ((P3S03Program.system basis pub).program.weight u g e)).tab
          (v.getD 22 zero :: v.take 22) =
        add (add (krMatrixClosed s03Cells (u.take 6) ((v.take 22).take 6) ((u.drop 6).take 5) (u.drop 11)
              (((v.take 22).drop 6).take 5) ((v.take 22).drop 11) g)
          (den s03.inputCount (program s03).ops (inputs u v g pub) (program s03).matrix))
          (P3MaskClosed.maskClosed basis P3S03Program.maskAt 22 u g e ((v.take 22).take 6)
            ((v.take 22).drop 6)) := by
  rw [← roundConst_closed two pub u g hu, ← roundMatrix_closed two pub u (v.take 22) g hu (by simp [hv]),
    ← P3MaskClosed.maskMatrix_closed two basis u (v.take 22) g e hu (by simp [hv])]
  exact close_values two lay basis u v g e pub hu hv

end Ring

end Dreggference.Evm.P3OrdinaryTape

open Dreggference.Evm.P3OrdinaryTape in
#assert_std_axioms s03Row_keccak s03Gates_sorted s03Cells_placed roundConst_closed roundMatrix_closed
  close_closed
