-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3OrdinarySpec

/-!
# The Keccak round gates' share in closed form

Both relations lay their Keccak round gates out the same way: a round sits in
a 32-word cell `c`, its chi gate `j < 25` is gate `32 c + j`, it reads lanes
`0 ..< 25` of cell `c` through `rhoPiLimb` (`bLin`) and lane `j` of the
successor cell `c'`, and lane 0 carries the round constant `rc`
(`KeccakRow`). S03 places 48 ports' rounds at cells `32 p + t`; ExitP places
the states of ports below 22 at `P3ExitGraph.state`. This file evaluates the
share of such a placement `cs` in a gate system's constant and in the
extension of its weights, at a gate point `U ++ uL ++ uH` (6 bit, 5 lane and
the cell coordinates) and a table point `V ++ vL ++ vH`:

* `krConstClosed`: `Σ_c U_c · Σ_j L_j + γ² L_0 Σ_c U_c RC_c`, with `U_c` the
  cell weight of `uH`, `L_j` the lane weight of `uL` and `RC_c` the round
  constant's bits on `U`;
* `krMatrixClosed`: `(Σ_c U_c V_c) · krSame + (Σ_c U_c V_{c'}) · krNext`, where
  `krSame` is the 25 lanes' rank-one stencil (`sideW`: each term's shift
  correlation `opCorr` on the bit points times the read lane's weight) and
  `krNext` the successor's lane.

`krConst_closed` and `krMatrix_closed` prove that these are the extensions
of the gate bits' constants and weights for any row function whose rows on
the placed gates are `KeccakRow`s and blank on the other selected gates. The
four placement sums are what the round evaluators accumulate per port and
round; the stencils do not depend on the placement.
-/
namespace Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabKeccak
open Dreggference.Evm.P3Linear
open Dreggference.Evm.P3S03Program (constBit linBit opBit termBit opBit_lt)

/-! ## The rows -/

theorem bLin_lt (i : Nat) : ∀ t ∈ (bLin 0 i).terms, t.1 < 25 := by
  intro t ht
  have hl := piSrc_lt i
  simp only [bLin, thetaLin, SlabLin.xor, SlabLin.shift, colLin, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with h | (h | h | h | h | h) | (h | h | h | h | h) <;> subst h <;> omega

def shiftTerms (b : Nat) (ts : List (Nat × SlabShiftOp)) : List (Nat × SlabShiftOp) :=
  ts.map fun t => (b + t.1, t.2)

theorem bLin_shift (b i : Nat) : (bLin b i).terms = shiftTerms b (bLin 0 i).terms := by
  simp [bLin, thetaLin, SlabLin.xor, SlabLin.shift, colLin, shiftTerms]

/-- The terms of the three sides of chi gate `j`, on lanes of cell 0. -/
def krA (j : Nat) : List (Nat × SlabShiftOp) := (bLin 0 ((j + 1) % 5 + 5 * (j / 5))).terms
def krB (j : Nat) : List (Nat × SlabShiftOp) := (bLin 0 ((j + 2) % 5 + 5 * (j / 5))).terms
def krC (j : Nat) : List (Nat × SlabShiftOp) := (bLin 0 j).terms

/-- Row `r` is chi gate `j` of a round in cell `c` with successor cell `c'`
and round constant `rc`: `¬B[j+1] & B[j+2] = B[j] ⊕ next[j] ⊕ RC`. -/
structure KeccakRow (c c' : Nat) (rc : BitVec 64) (j : Nat) (r : SlabAndRow) : Prop where
  a_const : r.a.constWord = BitVec.allOnes 64
  b_const : r.b.constWord = 0#64
  c_const : r.c.constWord = if j = 0 then rc else 0#64
  a_terms : r.a.terms = shiftTerms (32 * c) (krA j)
  b_terms : r.b.terms = shiftTerms (32 * c) (krB j)
  c_terms : r.c.terms.Perm (shiftTerms (32 * c) (krC j) ++ [(32 * c' + j, .id)])

/-- The gates of a placement: lanes `0 ..< 25` of each cell. -/
def krGates (cs : List (Nat × Nat × BitVec 64)) : List Nat :=
  cs.flatMap fun x => (List.range 25).map (32 * x.1 + ·)

/-! ## The closed forms -/

section Ring
variable {R : Type} [LawfulIntegralDomain R]

/-- The correlation of a shift: `Σ_b U_b V_{op(b)}` over the bits `b` the
shift reads. -/
def opCorr (U V : List R) (op : SlabShiftOp) : R :=
  total ((List.range 64).map fun b => mul (tab U b) ((opBit op b).elim zero (tab V)))

/-- A side's terms: each shift's correlation times the read lane's weight. -/
def sideW (U V L : List R) (ts : List (Nat × SlabShiftOp)) : R :=
  total (ts.map fun t => mul (opCorr U V t.2) (tab L t.1))

/-- The bits of a constant on the bit point. -/
def bitsVal (U : List R) (c : BitVec 64) : R := mle (fun b => bitVal (c.getLsbD b)) U

/-- The stencil of the 25 chi gates on the lanes of their own cell. -/
def krSame (U V uL vL : List R) (g : R) : R :=
  total ((List.range 25).map fun j => mul (tab uL j)
    (add (sideW U V vL (krA j)) (mul g (add (sideW U V vL (krB j)) (mul g (sideW U V vL (krC j)))))))

/-- The stencil of the 25 chi gates on the lanes of the successor cell. -/
def krNext (U V uL vL : List R) (g : R) : R :=
  mul (mul g g) (mul (opCorr U V .id) (total ((List.range 25).map fun j => mul (tab uL j) (tab vL j))))

/-- **The round gates' constant**: the active cells' weight times the lane
weights, and `γ²` times lane 0 times the cells' round constants. -/
def krConstClosed (cs : List (Nat × Nat × BitVec 64)) (U uL uH : List R) (g : R) : R :=
  add (mul (total (cs.map fun x => tab uH x.1)) (total ((List.range 25).map (tab uL))))
    (mul (mul (mul g g) (tab uL 0)) (total (cs.map fun x => mul (tab uH x.1) (bitsVal U x.2.2))))

/-- **The round gates' matrix reading**: the cells read in their own round
and in their successor, each against its stencil. -/
def krMatrixClosed (cs : List (Nat × Nat × BitVec 64)) (U V uL uH vL vH : List R) (g : R) : R :=
  add (mul (total (cs.map fun x => mul (tab uH x.1) (tab vH x.1))) (krSame U V uL vL g))
    (mul (total (cs.map fun x => mul (tab uH x.1) (tab vH x.2.1))) (krNext U V uL vL g))

/-- The three sides' weights of row `r` on gate bit `b` at table bit `w`. -/
def rowL (g : R) (r : SlabAndRow) (b w : Nat) : R :=
  add (linBit r.a b (unit w)) (mul g (add (linBit r.b b (unit w)) (mul g (linBit r.c b (unit w)))))

/-! ## Sums -/

theorem total_perm {α : Type} (F : α → R) {l l' : List α} (h : l.Perm l') :
    total (l.map F) = total (l'.map F) := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, total_cons, ih]
  | swap x y l =>
    simp only [List.map_cons, total_cons]
    rw [← add_assoc, add_comm (F y), add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumTo_single (f : Nat → R) {a N : Nat} (ha : a < N) :
    sumTo (fun h => if h = a then f h else zero) N = f a := by
  rw [← sumTo_mul_unit f a N ha]
  apply sumTo_congr
  intro h _
  by_cases e : h = a
  · subst e
    rw [if_pos rfl, show unit h h = (one : R) from if_pos rfl, LawfulCommRing.mul_one]
  · rw [if_neg e, show unit h a = (zero : R) from if_neg (Ne.symm e), mul_zero]

theorem sumTo_mem (f : Nat → R) (N : Nat) :
    ∀ L : List Nat, L.Nodup → (∀ n ∈ L, n < N) →
      sumTo (fun h => if h ∈ L then f h else zero) N = total (L.map f)
  | [], _, _ => sumTo_eq_zero _ fun _ _ => rfl
  | a :: L, hn, hl => by
    rw [List.nodup_cons] at hn
    have e : (fun h => if h ∈ a :: L then f h else zero) =
        fun h => add (if h = a then f h else zero) (if h ∈ L then f h else zero) := by
      funext h
      by_cases h1 : h = a
      · subst h1
        rw [if_pos List.mem_cons_self, if_pos rfl, if_neg hn.1, add_zero]
      · rw [if_neg h1, zero_add]
        by_cases h2 : h ∈ L
        · rw [if_pos (List.mem_cons_of_mem _ h2), if_pos h2]
        · rw [if_neg (fun m => (List.mem_cons.1 m).elim h1 h2), if_neg h2]
    rw [e, sumTo_add, sumTo_single f (hl a List.mem_cons_self),
      sumTo_mem f N L hn.2 fun n h => hl n (List.mem_cons_of_mem _ h)]
    rfl

/-- **The extension over the gate bits of a table carried by a list of
gates.** -/
theorem mle_onGates (two : ∀ x : R, add x x = zero) (L : List Nat) (hL : L.Nodup) (F : Nat → Nat → R)
    (U T : List R) (hU : U.length = 6) (hl : ∀ n ∈ L, n < 2 ^ T.length) :
    mle (fun i => if i / 64 ∈ L then F (i / 64) (i % 64) else zero) (U ++ T) =
      total (L.map fun n => mul (tab T n) (mle (F n) U)) := by
  rw [mle_append]
  have h1 : (fun hi => mle (fun lo => if (lo + 2 ^ U.length * hi) / 64 ∈ L then
      F ((lo + 2 ^ U.length * hi) / 64) ((lo + 2 ^ U.length * hi) % 64) else zero) U) =
      fun hi => if hi ∈ L then mle (F hi) U else zero := by
    funext hi
    by_cases h : hi ∈ L
    · rw [if_pos h]
      apply mle_congr
      intro lo hlo
      rw [hU] at hlo ⊢
      rw [show (lo + 2 ^ 6 * hi) / 64 = hi by omega, show (lo + 2 ^ 6 * hi) % 64 = lo by omega, if_pos h]
    · rw [if_neg h, mle_congr U (w := fun _ => zero) (fun lo hlo => by
        rw [hU] at hlo ⊢
        rw [show (lo + 2 ^ 6 * hi) / 64 = hi by omega, if_neg h]), mle_const]
  rw [h1, ← sum_eq_mul_eq_mle]
  rw [sumTo_congr _ (g := fun h => if h ∈ L then mul (tab T h) (mle (F h) U) else zero) fun h _ => by
    by_cases hm : h ∈ L
    · rw [if_pos hm, if_pos hm, tab_eq two]
    · rw [if_neg hm, if_neg hm, mul_zero]]
  exact sumTo_mem _ _ L hL hl

/-! ## One gate -/

theorem bitsVal_ones (U : List R) (hU : U.length = 6) : bitsVal U (BitVec.allOnes 64) = one := by
  rw [bitsVal, mle_congr U (w := fun _ => one) fun b hb => by
    rw [hU] at hb
    rw [BitVec.getLsbD_allOnes, decide_eq_true (show b < 64 by simpa using hb)]
    rfl]
  exact mle_const one U

theorem bitsVal_zero (U : List R) : bitsVal U 0#64 = zero := by
  rw [bitsVal, show (fun b => bitVal ((0#64).getLsbD b) : Nat → R) = fun _ => zero from
    funext fun b => by rw [BitVec.getLsbD_zero]; rfl]
  exact mle_const zero U

/-- A gate's constants, over the gate bits. -/
theorem krRow_const (U : List R) (hU : U.length = 6) (g : R) {c c' : Nat} {rc : BitVec 64} {j : Nat}
    {r : SlabAndRow} (h : KeccakRow c c' rc j r) :
    mle (KC g r) U = add one (mul (mul g g) (if j = 0 then bitsVal U rc else zero)) := by
  unfold KC
  rw [mle_horner]
  show add (bitsVal U r.a.constWord) (mul g (add (bitsVal U r.b.constWord) (mul g (bitsVal U r.c.constWord)))) = _
  rw [h.a_const, h.b_const, h.c_const, bitsVal_ones U hU, bitsVal_zero, zero_add, ← mul_assoc]
  by_cases e : j = 0
  · rw [if_pos e, if_pos e]
  · rw [if_neg e, if_neg e, bitsVal_zero]

/-- A term's weights over the gate bits: its shift's correlation times the
read word's weight. -/
theorem mle_termW_corr (two : ∀ x : R, add x x = zero) (U V S : List R) (hU : U.length = 6)
    (x : Nat × SlabShiftOp) :
    mle (fun b => termW V S x b) U = mul (opCorr U V x.2) (tab S x.1) := by
  rw [← sum_eq_mul_eq_mle, hU, opCorr, total_range, mul_comm, ← sumTo_mul_left]
  apply sumTo_congr
  intro b _
  rw [← tab_eq two, mul_comm (tab S x.1)]
  unfold termW
  cases opBit x.2 b with
  | none => exact (mul_zero _).trans (by rw [show ((none : Option Nat).elim zero (tab V) : R) = zero from rfl,
      mul_zero, LawfulCommRing.zero_mul])
  | some s => exact (mul_assoc _ _ _).symm

theorem side_shift (two : ∀ x : R, add x x = zero) (U V vL vH : List R) (hU : U.length = 6)
    (hL : vL.length = 5) (c : Nat) (ts : List (Nat × SlabShiftOp)) (hts : ∀ t ∈ ts, t.1 < 32) :
    total ((shiftTerms (32 * c) ts).map fun x => mle (fun b => termW V (vL ++ vH) x b) U) =
      mul (tab vH c) (sideW U V vL ts) := by
  rw [sideW, ← total_map_mul_left, shiftTerms, List.map_map]
  apply total_map_congr
  intro t ht
  show mle (fun b => termW V (vL ++ vH) (32 * c + t.1, t.2) b) U = _
  have := hts t ht
  rw [mle_termW_corr two U V _ hU, tab_append, hL,
    show (32 * c + t.1) % 2 ^ 5 = t.1 by omega, show (32 * c + t.1) / 2 ^ 5 = c by omega]
  ac_rfl

theorem krA_lt (j : Nat) : ∀ t ∈ krA j, t.1 < 32 := fun t h => Nat.lt_trans (bLin_lt _ t h) (by decide)
theorem krB_lt (j : Nat) : ∀ t ∈ krB j, t.1 < 32 := fun t h => Nat.lt_trans (bLin_lt _ t h) (by decide)
theorem krC_lt (j : Nat) : ∀ t ∈ krC j, t.1 < 32 := fun t h => Nat.lt_trans (bLin_lt _ t h) (by decide)

/-- A gate's weights, over the gate bits. -/
theorem krRow_matrix (two : ∀ x : R, add x x = zero) (U V vL vH : List R) (hU : U.length = 6)
    (hL : vL.length = 5) (g : R) {c c' : Nat} {rc : BitVec 64} {j : Nat} (hj : j < 25) {r : SlabAndRow}
    (h : KeccakRow c c' rc j r) :
    mle (Kw g V (vL ++ vH) r) U =
      add (mul (tab vH c) (add (sideW U V vL (krA j)) (mul g (add (sideW U V vL (krB j))
          (mul g (sideW U V vL (krC j)))))))
        (mul (mul g g) (mul (opCorr U V .id) (mul (tab vL j) (tab vH c')))) := by
  unfold Kw
  rw [mle_horner, mle_total, mle_total, mle_total, total_perm _ h.c_terms, h.a_terms, h.b_terms,
    List.map_append, total_append, side_shift two U V vL vH hU hL c _ (krA_lt j),
    side_shift two U V vL vH hU hL c _ (krB_lt j), side_shift two U V vL vH hU hL c _ (krC_lt j)]
  show add _ (mul g (add _ (mul g (add _ (add (mle (fun b => termW V (vL ++ vH) (32 * c' + j, .id) b) U)
    zero))))) = _
  rw [add_zero, mle_termW_corr two U V _ hU, tab_append, hL,
    show (32 * c' + j) % 2 ^ 5 = j by omega, show (32 * c' + j) / 2 ^ 5 = c' by omega]
  generalize sideW U V vL (krA j) = A
  generalize sideW U V vL (krB j) = B
  generalize sideW U V vL (krC j) = C
  generalize opCorr U V .id = O
  simp only [left_distrib]
  ac_rfl

/-! ## The placement -/

variable (cs : List (Nat × Nat × BitVec 64)) (T : Nat → SlabAndRow) (P : Nat → Prop) [DecidablePred P]

/-- What the closed forms need of a row function `T` and the gates `P`
selects: the placed gates are selected and are `KeccakRow`s, the other
selected gates are blank, and the placed gates are distinct. -/
structure Placed : Prop where
  rows : ∀ x ∈ cs, ∀ j, j < 25 → KeccakRow x.1 x.2.1 x.2.2 j (T (32 * x.1 + j))
  sel : ∀ n ∈ krGates cs, P n
  blank : ∀ n, P n → n ∉ krGates cs → T n = ⟨SlabLin.zero, SlabLin.zero, SlabLin.zero⟩
  nodup : (krGates cs).Nodup

variable {cs T P}

theorem krGates_mem {n : Nat} (h : n ∈ krGates cs) : ∃ x ∈ cs, ∃ j, j < 25 ∧ n = 32 * x.1 + j := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  exact ⟨x, hx, j, List.mem_range.1 hj, rfl⟩

/-- Sum over the placed gates, cell by cell. -/
theorem total_krGates (F : Nat → R) :
    total ((krGates cs).map F) = total (cs.map fun x => total ((List.range 25).map fun j => F (32 * x.1 + j))) := by
  rw [krGates, total_flatMap]
  simp only [List.map_map, Function.comp_def]

theorem tab_cell (uL uH : List R) (hL : uL.length = 5) (c j : Nat) (hj : j < 32) :
    tab (uL ++ uH) (32 * c + j) = mul (tab uL j) (tab uH c) := by
  rw [tab_append, hL, show (32 * c + j) % 2 ^ 5 = j by omega, show (32 * c + j) / 2 ^ 5 = c by omega]

/-- **The placed gates' constant in closed form.** -/
theorem krConst_closed (two : ∀ x : R, add x x = zero) (hp : Placed cs T P) (U uL uH : List R)
    (hU : U.length = 6) (hL : uL.length = 5) (hlt : ∀ n ∈ krGates cs, n < 2 ^ (uL ++ uH).length) (g : R) :
    mle (fun i => if P (i / 64) then KC g (T (i / 64)) (i % 64) else zero) (U ++ (uL ++ uH)) =
      krConstClosed cs U uL uH g := by
  have e : (fun i => if P (i / 64) then KC g (T (i / 64)) (i % 64) else zero) =
      fun i => if i / 64 ∈ krGates cs then KC g (T (i / 64)) (i % 64) else zero := by
    funext i
    by_cases hm : i / 64 ∈ krGates cs
    · rw [if_pos (hp.sel _ hm), if_pos hm]
    · rw [if_neg hm]
      by_cases hP : P (i / 64)
      · rw [if_pos hP, hp.blank _ hP hm]
        simp only [KC, constBit, SlabLin.zero, BitVec.getLsbD_zero]
        rw [show (bitVal false : R) = zero from rfl, mul_zero, add_zero, mul_zero, add_zero]
      · rw [if_neg hP]
  rw [e, mle_onGates two _ hp.nodup (fun n b => KC g (T n) b) U _ hU hlt, total_krGates]
  have row : ∀ x ∈ cs, total ((List.range 25).map fun j => mul (tab (uL ++ uH) (32 * x.1 + j))
      (mle (KC g (T (32 * x.1 + j))) U)) =
        add (mul (tab uH x.1) (total ((List.range 25).map (tab uL))))
          (mul (mul (mul g g) (tab uL 0)) (mul (tab uH x.1) (bitsVal U x.2.2))) := by
    intro x hx
    rw [total_map_congr (g := fun j => add (mul (tab uH x.1) (tab uL j))
        (if j = 0 then mul (mul (mul g g) (tab uL 0)) (mul (tab uH x.1) (bitsVal U x.2.2)) else zero))
      fun j hj => by
        have hj := List.mem_range.1 hj
        rw [tab_cell uL uH hL _ _ (by omega), krRow_const U hU g (hp.rows x hx j hj)]
        by_cases e : j = 0
        · subst e
          rw [if_pos rfl, if_pos rfl, left_distrib, LawfulCommRing.mul_one]
          congr 1
          · exact mul_comm _ _
          · ac_rfl
        · rw [if_neg e, if_neg e, mul_zero, add_zero, LawfulCommRing.mul_one, mul_comm, add_zero]]
    rw [total_map_add, total_map_mul_left, total_range, total_range, sumTo_single (fun _ => _) (by decide)]
  rw [total_map_congr row, total_map_add, total_map_mul_right, total_map_mul_left]
  rfl

/-- The weights of the selected gates, swapped to the gate bits and read as
`Kw`, for rows whose words fit the table. -/
theorem round_weights_swap (two : ∀ x : R, add x x = zero) (u V S : List R) (hV : V.length = 6)
    (hfit : ∀ n, P n → ∀ l ∈ sides (T n), ∀ x ∈ l.terms, x.1 < 2 ^ S.length) (g : R) :
    mle (fun w => mle (fun i => if P (i / 64) then rowL g (T (i / 64)) (i % 64) w else zero) u) (V ++ S) =
      mle (fun i => if P (i / 64) then Kw g V S (T (i / 64)) (i % 64) else zero) u := by
  rw [← mle_swap (fun i w => if P (i / 64) then rowL g (T (i / 64)) (i % 64) w else zero) u (V ++ S)]
  congr 1
  funext i
  by_cases h : P (i / 64)
  · simp only [if_pos h]
    have hb : i % 64 < 64 := Nat.mod_lt _ (by decide)
    have f := hfit _ h
    unfold rowL
    rw [mle_horner, mle_linBit two _ _ hV (fun x hx => f _ (by simp [sides]) x hx) hb,
      mle_linBit two _ _ hV (fun x hx => f _ (by simp [sides]) x hx) hb,
      mle_linBit two _ _ hV (fun x hx => f _ (by simp [sides]) x hx) hb]
    rfl
  · simp only [if_neg h]
    exact mle_const zero _

/-- **The placed gates' matrix reading in closed form.** -/
theorem krMatrix_closed (two : ∀ x : R, add x x = zero) (hp : Placed cs T P) (U V uL uH vL vH : List R)
    (hU : U.length = 6) (hV : V.length = 6) (hL : uL.length = 5) (hvL : vL.length = 5)
    (hlt : ∀ n ∈ krGates cs, n < 2 ^ (uL ++ uH).length)
    (hfit : ∀ n, P n → ∀ l ∈ sides (T n), ∀ x ∈ l.terms, x.1 < 2 ^ (vL ++ vH).length) (g : R) :
    mle (fun w => mle (fun i => if P (i / 64) then rowL g (T (i / 64)) (i % 64) w else zero)
        (U ++ (uL ++ uH))) (V ++ (vL ++ vH)) =
      krMatrixClosed cs U V uL uH vL vH g := by
  rw [round_weights_swap two _ V _ hV hfit]
  have e : (fun i => if P (i / 64) then Kw g V (vL ++ vH) (T (i / 64)) (i % 64) else zero) =
      fun i => if i / 64 ∈ krGates cs then Kw g V (vL ++ vH) (T (i / 64)) (i % 64) else zero := by
    funext i
    by_cases hm : i / 64 ∈ krGates cs
    · rw [if_pos (hp.sel _ hm), if_pos hm]
    · rw [if_neg hm]
      by_cases hP : P (i / 64)
      · rw [if_pos hP, hp.blank _ hP hm]
        show add (total []) (mul g (add (total []) (mul g (total [])))) = zero
        rw [total_nil, mul_zero, add_zero, mul_zero, add_zero]
      · rw [if_neg hP]
  rw [e, mle_onGates two _ hp.nodup (fun n b => Kw g V (vL ++ vH) (T n) b) U _ hU hlt, total_krGates]
  have row : ∀ x ∈ cs, total ((List.range 25).map fun j => mul (tab (uL ++ uH) (32 * x.1 + j))
      (mle (Kw g V (vL ++ vH) (T (32 * x.1 + j))) U)) =
        add (mul (mul (tab uH x.1) (tab vH x.1)) (krSame U V uL vL g))
          (mul (mul (tab uH x.1) (tab vH x.2.1)) (krNext U V uL vL g)) := by
    intro x hx
    rw [total_map_congr (g := fun j => add (mul (mul (tab uH x.1) (tab vH x.1)) (mul (tab uL j)
          (add (sideW U V vL (krA j)) (mul g (add (sideW U V vL (krB j)) (mul g (sideW U V vL (krC j))))))))
        (mul (mul (tab uH x.1) (tab vH x.2.1)) (mul (mul g g) (mul (opCorr U V .id) (mul (tab uL j) (tab vL j))))))
      fun j hj => by
        have hj := List.mem_range.1 hj
        rw [tab_cell uL uH hL _ _ (by omega), krRow_matrix two U V vL vH hU hvL g hj (hp.rows x hx j hj),
          left_distrib]
        congr 1 <;> ac_rfl]
    rw [total_map_add, total_map_mul_left, total_map_mul_left, krSame, krNext, total_map_mul_left,
      total_map_mul_left]
  rw [total_map_congr row, total_map_add, total_map_mul_right, total_map_mul_right]
  rfl

end Ring

end Dreggference.Evm.P3OrdinaryTape

open Dreggference.Evm.P3OrdinaryTape in
#assert_std_axioms bLin_lt bLin_shift mle_onGates krRow_const krRow_matrix krConst_closed krMatrix_closed
