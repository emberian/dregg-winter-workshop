import Dsig.Verifier.WordRowsSpec
import Dsig.Verifier.WiringSums

/-! # `Dsig.Verifier.WordRowsBlocks`: the word-row weights sub-cube by sub-cube, blocks in closed form

`Dsig.Verifier.WordRowsSpec` states a word system's step weight and constant offset as sums
over its entries, one entry per term of every row, block instances expanded. The verifier
(`eval_step_weight_sides`, `compute_const_sum_sides`) never expands a block: it evaluates each
placed sub-cube at the outer point's high coordinates once (`hi`, `eq_at_index(r_i[cv..],
row_base >> cv)`), and a block's instances through sums whose cost does not grow with `count`.
This module states those per-sub-cube forms and proves each equal to the entries' sum.

* `flatAt` / `flatConstAt`: the flat rows, `hi · Σ_i eq(r_t, i) · (row i's sum)`.
* `Block.weightAt`: `hi · Σ_c refCoeff c · strideSum(r_k, ρ_w, off_c, stride_c, count)` over the
  block's `.affine off stride` codes `c`, `refCoeff c` collecting the template's terms with code
  `c` (`ref_coeff` in the Rust). `WiringSums.strideSum` is the sum over instances that
  `Dsig.Verifier.WiringC.strideSum` computes by the carry automaton (`WiringCSound.strideSum_eq`).
* `Block.constAt`: `hi · (constBase · eqPrefixSum(r_k, count) +
  evalIndexBitSumWeighted(r_k, idxBase, count, indexW))`: the template's own constants once
  against the instance prefix sum, and the `.index` codes through the index-bit carry
  automaton of `UniformRowBlockSound` with the per-bit weights `indexW` (`idx_bit_weight`).

The theorems (`flat_eq`, `block_eq`, `flatConst_eq`, `blockConst_eq`) need only what the
placement gives: an aligned base, the sub-cube's variables within the point, `count ≤ 2^iv`
and the template within `2^tv`. Nothing is required of a stride or an offset. The constant
offset of a block also needs characteristic two and at most 64 instance coordinates (the
automata's own conditions). `WordSys.weight_eq_items` and `WordSys.constSum_eq_items` assemble
them over `WordSys.placed`. -/

namespace Dsig.Verifier.WordRowsSpec

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.UniformRowBlockSound (eqVec eqVec_append eqVec_add_pow sumTo_comm_local
  sumTo_mul_right_local sumTo_unique sumTo_zero eqPrefixSum eqPrefixSum_sound evalIndexBitSumWeighted
  evalIndexBitSumWeighted_sound weightedBits boolNat boolNat_false boolNat_true boolNat_testBit
  boolSum sumTo_high_bit eqVec_take_succ_add)
open Dsig.Verifier.WiringSpec (ceilLog2 le_pow_ceilLog2 sumList sumList_map_congr eqVec_block)
open Dsig.Verifier.WiringSums (strideSum)
open Dsig.Sheetpan (srcBit)

set_option autoImplicit false

section Forms

variable {F : Type} [LawfulCommRing F]

/-- `Σ_s s_s · Σ_{terms u of side s} g u`. -/
def rowSum (sides : List F) (R : Row) (g : Nat × Nat → F) : F :=
  sumTo (fun s => mul (sideW sides s) (sumList ((R.side s).terms.map g))) 3

/-- `Σ_s s_s · opBits 0 (const of side s)`: a row's own constants. -/
def rowConst (sides : List F) (R : Row) (rJ : List F) : F :=
  sumTo (fun s => mul (sideW sides s) (opBits 0 (R.side s).const rJ)) 3

/-- `eq(r_i[vars..], base >> vars)`: the sub-cube's selector at the outer point's high
coordinates. -/
def Placed.hi (P : Placed) (rI : List F) : F := eqVec (rI.drop P.vars) (P.base / 2 ^ P.vars)

/-- The template (or flat row) coordinates. -/
def Placed.rT (P : Placed) (rI : List F) : List F := rI.take P.tv

/-- The instance coordinates. -/
def Placed.rK (P : Placed) (rI : List F) : List F := (rI.drop P.tv).take P.iv

/-- The flat rows' step weight. -/
def flatAt (S : WordSys) (P : Placed) (sides rJ rI ρJ ρW : List F) : F :=
  mul (P.hi rI) (sumTo (fun i => mul (eqVec (P.rT rI) i)
    (rowSum sides (S.flat.getD i {}) fun u => mul (eqVec ρW u.1) (kernel u.2 rJ ρJ)))
    S.flat.length)

/-- The flat rows' constant offset. -/
def flatConstAt (S : WordSys) (P : Placed) (sides rJ rI : List F) : F :=
  mul (P.hi rI) (sumTo (fun i => mul (eqVec (P.rT rI) i) (rowConst sides (S.flat.getD i {}) rJ))
    S.flat.length)

/-- `ref_coeff[c]`: the template's terms with code `c`, each weighted by its row and side. -/
def Block.refCoeff (B : Block) (sides rJ ρJ rT : List F) (c : Nat) : F :=
  sumTo (fun t => mul (eqVec rT t)
    (rowSum sides (B.rows.getD t {}) fun u => if u.1 = c then kernel u.2 rJ ρJ else zero))
    B.rows.length

/-- The instances' sum of a code: `strideSum` for `.affine off stride`, zero otherwise. -/
def Block.refSum (B : Block) (rK ρW : List F) (c : Nat) : F :=
  match B.refs[c]? with
  | some (.affine off stride) => strideSum rK ρW off stride B.count
  | _ => zero

/-- A block's step weight in closed form. -/
def Block.weightAt (B : Block) (P : Placed) (sides rJ rI ρJ ρW : List F) : F :=
  mul (P.hi rI) (sumTo (fun c => mul (B.refCoeff sides rJ ρJ (P.rT rI) c) (B.refSum (P.rK rI) ρW c))
    B.refs.length)

/-- `Σ_{dst, srcBit op dst = some src} eq(r_j, dst)`: the bit profile of a shift. -/
def srcW (op src : Nat) (rJ : List F) : F :=
  sumTo (fun dst => if srcBit op dst = some src then eqVec rJ dst else zero) 64

/-- The template's own constants, weighted by row and side. -/
def Block.constBase (B : Block) (sides rJ rT : List F) : F :=
  sumTo (fun t => mul (eqVec rT t) (rowConst sides (B.rows.getD t {}) rJ)) B.rows.length

/-- `idx_bit_weight[src]`: the template's `.index` terms' weight on bit `src` of the index. -/
def Block.indexW (B : Block) (sides rJ rT : List F) (src : Nat) : F :=
  sumTo (fun t => mul (eqVec rT t) (rowSum sides (B.rows.getD t {}) fun u =>
    match B.refs[u.1]? with
    | some .index => srcW u.2 src rJ
    | _ => zero)) B.rows.length

/-- A block's constant offset in closed form. -/
def Block.constAt (B : Block) (P : Placed) (sides rJ rI : List F) : F :=
  mul (P.hi rI) (add (mul (B.constBase sides rJ (P.rT rI)) (eqPrefixSum (P.rK rI) B.count))
    (evalIndexBitSumWeighted (P.rK rI) B.idxBase B.count (B.indexW sides rJ (P.rT rI))))

/-- A placed sub-cube's step weight. -/
def WordSys.itemAt (S : WordSys) (sides rJ rI ρJ ρW : List F) (P : Placed) : F :=
  match P.kind with
  | .flat => flatAt S P sides rJ rI ρJ ρW
  | .block b => (S.blocks.getD b default).weightAt P sides rJ rI ρJ ρW

/-- A placed sub-cube's constant offset. -/
def WordSys.itemConstAt (S : WordSys) (sides rJ rI : List F) (P : Placed) : F :=
  match P.kind with
  | .flat => flatConstAt S P sides rJ rI
  | .block b => (S.blocks.getD b default).constAt P sides rJ rI

end Forms

/-! ## Linearity of the row sums -/

section Linear

variable {F : Type} [LawfulCommRing F]

theorem rowSum_mul_left (sides : List F) (R : Row) (g : Nat × Nat → F) (c : F) :
    mul c (rowSum sides R g) = rowSum sides R fun u => mul c (g u) := by
  unfold rowSum
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro s _
  rw [sumList_mul_left c (R.side s).terms g]
  field_alg

theorem sumTo_rowSum (sides : List F) (R : Row) (g : Nat → Nat × Nat → F) (n : Nat) :
    sumTo (fun k => rowSum sides R (g k)) n = rowSum sides R fun u => sumTo (fun k => g k u) n := by
  unfold rowSum
  rw [sumTo_comm_local]
  apply sumTo_congr
  intro s _
  rw [sumTo_mul_left, sumTo_sumList]

theorem rowSum_congr (sides : List F) (R : Row) (g h : Nat × Nat → F)
    (hgh : ∀ u, g u = h u) : rowSum sides R g = rowSum sides R h := by
  rw [funext hgh]

end Linear

/-! ## One row's entries -/

section Rows

variable {F : Type} [LawfulCommRing F]

/-- A template term's weight in instance `k` (without its row and side): an `.affine off stride`
code reads word `off + k · stride`. -/
def Block.affineTerm (B : Block) (k : Nat) (rJ ρJ ρW : List F) (u : Nat × Nat) : F :=
  match B.refs[u.1]? with
  | some (.affine off stride) => mul (eqVec ρW (off + k * stride)) (kernel u.2 rJ ρJ)
  | _ => zero

/-- A template term's constant in instance `k`: an `.index` code is `idxBase + k`. -/
def Block.indexTerm (B : Block) (k : Nat) (rJ : List F) (u : Nat × Nat) : F :=
  match B.refs[u.1]? with
  | some .index => opBits u.2 (B.idxBase + k) rJ
  | _ => zero

theorem sumList_single (a : F) : sumList [a] = a := add_zero a

theorem row_entries_sum (sides rJ rI ρJ ρW : List F) (pos : Nat) (R : Row) :
    sumList ((R.entries pos).map (Entry.weight sides rJ rI ρJ ρW)) =
      mul (eqVec rI pos) (rowSum sides R fun u => mul (eqVec ρW u.1) (kernel u.2 rJ ρJ)) := by
  unfold Row.entries
  rw [sumList_flatMap, sumList_range, rowSum, ← sumTo_mul_left]
  apply sumTo_congr
  intro s _
  rw [List.map_map, sumList_map_congr (R.side s).terms
    (Entry.weight sides rJ rI ρJ ρW ∘ fun t => ⟨pos, s, t.1, t.2⟩)
    (fun u => mul (mul (sideW sides s) (eqVec rI pos)) (mul (eqVec ρW u.1) (kernel u.2 rJ ρJ)))
    (fun _ _ => rfl), sumList_mul_left]
  field_alg

theorem block_row_entries_sum (sides rJ rI ρJ ρW : List F) (B : Block) (k pos : Nat) (R : Row) :
    sumList ((B.rowEntries k pos R).map (Entry.weight sides rJ rI ρJ ρW)) =
      mul (eqVec rI pos) (rowSum sides R (B.affineTerm k rJ ρJ ρW)) := by
  unfold Block.rowEntries
  rw [sumList_flatMap, sumList_range, rowSum, ← sumTo_mul_left]
  apply sumTo_congr
  intro s _
  rw [sumList_flatMap, sumList_map_congr (R.side s).terms
    (fun u => sumList ((B.termEntries k pos s u).map (Entry.weight sides rJ rI ρJ ρW)))
    (fun u => mul (mul (sideW sides s) (eqVec rI pos)) (B.affineTerm k rJ ρJ ρW u)) (fun u _ => by
      cases h : B.refs[u.1]? with
      | none => simp only [Block.termEntries, Block.affineTerm, h, List.map_nil, mul_zero]; rfl
      | some ref =>
        cases ref with
        | affine off stride =>
          simp only [Block.termEntries, Block.affineTerm, h, List.map_cons, List.map_nil,
            sumList_single]
          rfl
        | index => simp only [Block.termEntries, Block.affineTerm, h, List.map_nil, mul_zero]; rfl),
    sumList_mul_left]
  field_alg

theorem opBits_zero (op : Nat) (rJ : List F) : opBits op 0 rJ = zero :=
  sumTo_eq_zero _ fun dst _ => by
    cases srcBit op dst <;> simp [Nat.zero_testBit]

theorem side_consts_sum (sides rJ rI : List F) (pos s : Nat) (S : Side) :
    sumList ((S.consts pos s).map (ConstEntry.weight sides rJ rI)) =
      mul (mul (sideW sides s) (eqVec rI pos)) (opBits 0 S.const rJ) := by
  unfold Side.consts
  split
  · next h => rw [h, opBits_zero, mul_zero]; rfl
  · simp only [List.map_cons, List.map_nil, sumList_single]; rfl

theorem row_consts_sum (sides rJ rI : List F) (pos : Nat) (R : Row) :
    sumList ((R.consts pos).map (ConstEntry.weight sides rJ rI)) =
      mul (eqVec rI pos) (rowConst sides R rJ) := by
  unfold Row.consts
  rw [sumList_flatMap, sumList_range, rowConst, ← sumTo_mul_left]
  apply sumTo_congr
  intro s _
  rw [side_consts_sum]
  field_alg

theorem block_row_consts_sum (sides rJ rI : List F) (B : Block) (k pos : Nat) (R : Row) :
    sumList ((B.rowConsts k pos R).map (ConstEntry.weight sides rJ rI)) =
      mul (eqVec rI pos) (add (rowConst sides R rJ) (rowSum sides R (B.indexTerm k rJ))) := by
  unfold Block.rowConsts
  rw [sumList_flatMap, sumList_range, rowConst, rowSum, ← sumTo_add, ← sumTo_mul_left]
  apply sumTo_congr
  intro s _
  rw [List.map_append, sumList_append, side_consts_sum, sumList_flatMap,
    sumList_map_congr (R.side s).terms
    (fun u => sumList ((B.termConsts k pos s u).map (ConstEntry.weight sides rJ rI)))
    (fun u => mul (mul (sideW sides s) (eqVec rI pos)) (B.indexTerm k rJ u)) (fun u _ => by
      cases h : B.refs[u.1]? with
      | none => simp only [Block.termConsts, Block.indexTerm, h, List.map_nil, mul_zero]; rfl
      | some ref =>
        cases ref with
        | affine off stride =>
          simp only [Block.termConsts, Block.indexTerm, h, List.map_nil, mul_zero]; rfl
        | index =>
          simp only [Block.termConsts, Block.indexTerm, h, List.map_cons, List.map_nil,
            sumList_single]
          rfl),
    sumList_mul_left]
  field_alg

end Rows

/-! ## Sub-cubes -/

section Items

variable {F : Type} [LawfulCommRing F]

/-- `eq(r_i, base + (t + 2^tv k)) = hi · eq(r_k, k) · eq(r_t, t)` at an aligned base. -/
theorem eqVec_pos (P : Placed) (rI : List F) (k t : Nat) (hv : P.vars ≤ rI.length)
    (hal : 2 ^ P.vars ∣ P.base) (hk : k < 2 ^ P.iv) (ht : t < 2 ^ P.tv) :
    eqVec rI (P.base + (t + 2 ^ P.tv * k)) =
      mul (P.hi rI) (mul (eqVec (P.rK rI) k) (eqVec (P.rT rI) t)) :=
  eqVec_block rI P.tv P.iv P.base k t hv hal hk ht

/-- **The flat rows' entries sum to `flatAt`.** Who discharges the hypotheses: the placement
(`WordSys.placed_facts`). -/
theorem flat_eq (S : WordSys) (P : Placed) (sides rJ rI ρJ ρW : List F) (hk : P.kind = .flat)
    (hiv : P.iv = 0) (hf : S.flat.length ≤ 2 ^ P.tv) (hv : P.vars ≤ rI.length)
    (hal : 2 ^ P.vars ∣ P.base) :
    sumList ((S.itemRows Row.entries Block.rowEntries P).map (Entry.weight sides rJ rI ρJ ρW)) =
      flatAt S P sides rJ rI ρJ ρW := by
  unfold WordSys.itemRows
  rw [hk]
  dsimp only
  rw [sumList_flatMap, sumList_range, flatAt, ← sumTo_mul_left]
  apply sumTo_congr
  intro i hi
  have hpos := eqVec_pos P rI 0 i hv hal (by rw [hiv]; decide) (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at hpos
  have hK : eqVec (P.rK rI) 0 = (one : F) := by simp only [Placed.rK, hiv, List.take_zero]; rfl
  rw [row_entries_sum, hpos, hK]
  field_alg

/-- **The flat rows' constant entries sum to `flatConstAt`.** -/
theorem flatConst_eq (S : WordSys) (P : Placed) (sides rJ rI : List F) (hk : P.kind = .flat)
    (hiv : P.iv = 0) (hf : S.flat.length ≤ 2 ^ P.tv) (hv : P.vars ≤ rI.length)
    (hal : 2 ^ P.vars ∣ P.base) :
    sumList ((S.itemRows Row.consts Block.rowConsts P).map (ConstEntry.weight sides rJ rI)) =
      flatConstAt S P sides rJ rI := by
  unfold WordSys.itemRows
  rw [hk]
  dsimp only
  rw [sumList_flatMap, sumList_range, flatConstAt, ← sumTo_mul_left]
  apply sumTo_congr
  intro i hi
  have hpos := eqVec_pos P rI 0 i hv hal (by rw [hiv]; decide) (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at hpos
  have hK : eqVec (P.rK rI) 0 = (one : F) := by simp only [Placed.rK, hiv, List.take_zero]; rfl
  rw [row_consts_sum, hpos, hK]
  field_alg

/-- A block's sum over its instances and template rows, at an aligned base, factors as
`hi · Σ_t eq(r_t, t) Σ_k eq(r_k, k) · g k t`. -/
theorem block_factor (P : Placed) (rI : List F) (count T : Nat) (g : Nat → Nat → F)
    (hv : P.vars ≤ rI.length) (hal : 2 ^ P.vars ∣ P.base) (hc : count ≤ 2 ^ P.iv)
    (hT : T ≤ 2 ^ P.tv) :
    sumTo (fun k => sumTo (fun t => mul (eqVec rI (P.base + (t + 2 ^ P.tv * k))) (g k t)) T) count =
      mul (P.hi rI) (sumTo (fun t => mul (eqVec (P.rT rI) t)
        (sumTo (fun k => mul (eqVec (P.rK rI) k) (g k t)) count)) T) := by
  rw [sumTo_congr _ (fun k hk => sumTo_congr _ (fun t ht => by
    rw [eqVec_pos P rI k t hv hal (by omega) (by omega)]))]
  rw [sumTo_comm_local, ← sumTo_mul_left]
  apply sumTo_congr
  intro t _
  rw [← sumTo_mul_left, ← sumTo_mul_left]
  apply sumTo_congr
  intro k _
  field_alg

/-- Collecting the template's terms by code. -/
theorem regroup (B : Block) (sides rJ ρJ rT : List F) (h : Nat → F)
    (hh : ∀ c, B.refs.length ≤ c → h c = zero) :
    sumTo (fun t => mul (eqVec rT t)
      (rowSum sides (B.rows.getD t {}) fun u => mul (kernel u.2 rJ ρJ) (h u.1))) B.rows.length =
      sumTo (fun c => mul (B.refCoeff sides rJ ρJ rT c) (h c)) B.refs.length := by
  unfold Block.refCoeff
  rw [sumTo_congr _ (fun c _ => (sumTo_mul_right_local _ _ _).symm), sumTo_comm_local]
  apply sumTo_congr
  intro t _
  rw [sumTo_congr _ (fun c _ => by rw [mul_assoc, mul_comm (rowSum _ _ _) (h c), rowSum_mul_left]),
    sumTo_mul_left, sumTo_rowSum]
  congr 1
  apply rowSum_congr
  intro u
  by_cases hu : u.1 < B.refs.length
  · rw [sumTo_unique _ _ u.1 hu (fun c _ hc => by
      rw [ite_eq_right (fun e => hc e.symm), mul_zero]), ite_eq_left rfl, mul_comm]
  · rw [hh u.1 (by omega), mul_zero]
    exact (sumTo_eq_zero _ fun c hc => by rw [ite_eq_right (by omega), mul_zero]).symm

/-- **A block's entries sum to its closed form `Block.weightAt`.** Nothing is required of the
strides and offsets of its codes. Who discharges the hypotheses: the placement
(`WordSys.placed_facts`): `count ≤ 2^iv`, the template within `2^tv`, the sub-cube within the
point and aligned. -/
theorem block_eq (S : WordSys) (P : Placed) (b : Nat) (sides rJ rI ρJ ρW : List F)
    (hk : P.kind = .block b) (hc : (S.blocks.getD b default).count ≤ 2 ^ P.iv)
    (hT : (S.blocks.getD b default).rows.length ≤ 2 ^ P.tv) (hv : P.vars ≤ rI.length)
    (hal : 2 ^ P.vars ∣ P.base) :
    sumList ((S.itemRows Row.entries Block.rowEntries P).map (Entry.weight sides rJ rI ρJ ρW)) =
      (S.blocks.getD b default).weightAt P sides rJ rI ρJ ρW := by
  unfold WordSys.itemRows
  rw [hk]
  dsimp only
  generalize S.blocks.getD b default = B at hc hT ⊢
  rw [sumList_flatMap, sumList_range]
  rw [sumTo_congr _ (fun k _ => by rw [sumList_flatMap, sumList_range])]
  rw [sumTo_congr _ (fun k _ => sumTo_congr _ (fun t _ => block_row_entries_sum ..))]
  rw [block_factor P rI B.count B.rows.length _ hv hal hc hT, Block.weightAt]
  congr 1
  rw [← regroup B sides rJ ρJ (P.rT rI) (B.refSum (P.rK rI) ρW) (fun c hc' => by
    simp only [Block.refSum, List.getElem?_eq_none hc'])]
  apply sumTo_congr
  intro t _
  congr 1
  rw [sumTo_congr _ (fun k _ => rowSum_mul_left ..), sumTo_rowSum]
  apply rowSum_congr
  intro u
  unfold Block.affineTerm Block.refSum
  cases B.refs[u.1]? with
  | none => exact (sumTo_eq_zero _ fun _ _ => mul_zero _).trans (mul_zero _).symm
  | some ref =>
    cases ref with
    | affine off stride =>
      dsimp only
      unfold strideSum
      rw [← sumTo_mul_left]
      exact sumTo_congr _ fun k _ => by field_alg
    | index => exact (sumTo_eq_zero _ fun _ _ => mul_zero _).trans (mul_zero _).symm

/-- Exchanging a sum over instances with a sum over bits under a bit test. -/
theorem sum_swap_ite (e w : Nat → F) (b : Nat → Nat → Bool) (m n : Nat) :
    sumTo (fun k => mul (e k) (sumTo (fun j => if b k j = true then w j else zero) n)) m =
      sumTo (fun j => mul (w j) (sumTo (fun k => if b k j = true then e k else zero) m)) n := by
  rw [sumTo_congr _ (fun k _ => (sumTo_mul_left _ _ _).symm), sumTo_comm_local]
  apply sumTo_congr
  intro j _
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro k _
  cases b k j
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
  · simp only [↓reduceIte]; exact mul_comm _ _

/-- The bits of a shifted constant, bit by bit of the constant: `opBits op x = Σ_{j, bit j of x}
srcW op j`. -/
theorem opBits_eq (op x : Nat) (rJ : List F) :
    opBits op x rJ = sumTo (fun j => if x.testBit j then srcW op j rJ else zero) 64 := by
  unfold opBits srcW
  symm
  rw [sumTo_congr (f := fun j => if x.testBit j then
      sumTo (fun dst => if srcBit op dst = some j then eqVec rJ dst else zero) 64 else zero)
    (g := fun j => sumTo (fun dst => if srcBit op dst = some j then
      (if x.testBit j then eqVec rJ dst else zero) else zero) 64) _ (fun j _ => by
    by_cases hb : x.testBit j
    · simp only [hb, ↓reduceIte]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact (sumTo_eq_zero _ fun dst _ => by split <;> rfl).symm)]
  rw [sumTo_comm_local]
  apply sumTo_congr
  intro dst hd
  exact sum_src op dst hd (fun j => if x.testBit j then eqVec rJ dst else zero)

/-- The `.index` codes of a block over its instances are the index-bit automaton's sum with the
weights `indexW`. -/
theorem index_part (B : Block) (sides rJ rT rK : List F) :
    sumTo (fun t => mul (eqVec rT t) (sumTo (fun k => mul (eqVec rK k)
      (rowSum sides (B.rows.getD t {}) (B.indexTerm k rJ))) B.count)) B.rows.length =
      sumTo (fun k => mul (eqVec rK k) (weightedBits (B.indexW sides rJ rT) (B.idxBase + k) 64))
        B.count := by
  symm
  unfold weightedBits
  rw [sum_swap_ite (eqVec rK) (B.indexW sides rJ rT) (fun k j => (B.idxBase + k).testBit j)]
  unfold Block.indexW
  rw [sumTo_congr _ (fun j _ => (sumTo_mul_right_local _ _ _).symm), sumTo_comm_local]
  apply sumTo_congr
  intro t _
  rw [sumTo_congr _ (fun j _ => by
    rw [mul_assoc, mul_comm (rowSum _ _ _), rowSum_mul_left]), sumTo_mul_left, sumTo_rowSum]
  rw [sumTo_congr _ (fun k _ => rowSum_mul_left ..), sumTo_rowSum]
  congr 1
  apply rowSum_congr
  intro u
  unfold Block.indexTerm
  cases B.refs[u.1]? with
  | none =>
    simp only [mul_zero]
    rw [sumTo_zero, sumTo_zero]
  | some ref =>
    cases ref with
    | affine off stride =>
      simp only [mul_zero]
      rw [sumTo_zero, sumTo_zero]
    | index =>
      dsimp only
      simp only [opBits_eq]
      exact (sumTo_congr _ fun j _ => mul_comm _ _).trans
        (sum_swap_ite (eqVec rK) (fun j => srcW u.2 j rJ)
          (fun k j => (B.idxBase + k).testBit j) B.count 64).symm

/-- **A block's constant entries sum to its closed form `Block.constAt`**: the template's own
constants against `eqPrefixSum`, the `.index` codes through `evalIndexBitSumWeighted`. Who
discharges the hypotheses: `h2` the field; the placement as in `block_eq`; `h64` that the
instance coordinates are at most 64 (`RowLayout` keeps every sub-cube below 56 variables). -/
theorem blockConst_eq (h2 : Char2 F) (S : WordSys) (P : Placed) (b : Nat) (sides rJ rI : List F)
    (hk : P.kind = .block b) (hc : (S.blocks.getD b default).count ≤ 2 ^ P.iv)
    (hT : (S.blocks.getD b default).rows.length ≤ 2 ^ P.tv) (hv : P.vars ≤ rI.length)
    (hal : 2 ^ P.vars ∣ P.base) (h64 : P.iv ≤ 64) :
    sumList ((S.itemRows Row.consts Block.rowConsts P).map (ConstEntry.weight sides rJ rI)) =
      (S.blocks.getD b default).constAt P sides rJ rI := by
  unfold WordSys.itemRows
  rw [hk]
  dsimp only
  generalize S.blocks.getD b default = B at hc hT ⊢
  have hlen : (P.rK rI).length = P.iv := by
    simp only [Placed.rK, List.length_take, List.length_drop]
    have : P.vars = P.tv + P.iv := rfl
    omega
  have hcK : B.count ≤ 2 ^ (P.rK rI).length := hlen ▸ hc
  rw [sumList_flatMap, sumList_range]
  rw [sumTo_congr _ (fun k _ => by rw [sumList_flatMap, sumList_range])]
  rw [sumTo_congr _ (fun k _ => sumTo_congr _ (fun t _ => block_row_consts_sum ..))]
  rw [block_factor P rI B.count B.rows.length _ hv hal hc hT, Block.constAt]
  congr 1
  rw [eqPrefixSum_sound h2 _ _ hcK, evalIndexBitSumWeighted_sound _ _ _ _ hcK (hlen ▸ h64),
    ← index_part]
  rw [sumTo_congr _ (fun t _ => by
    rw [sumTo_congr _ (fun k _ => left_distrib _ _ _), sumTo_add, left_distrib,
      sumTo_congr _ (fun k _ => mul_comm _ _), sumTo_mul_left])]
  rw [sumTo_add]
  congr 1
  unfold Block.constBase
  rw [← sumTo_mul_right_local]
  exact sumTo_congr _ fun t _ => by field_alg

end Items

/-! ## The placement and the whole system -/

section System

theorem layoutFrom_aligned : ∀ (its : List Item) (c : Nat),
    its.Pairwise (fun a b => b.vars ≤ a.vars) → (∀ it ∈ its, 2 ^ it.vars ∣ c) →
    ∀ P ∈ layoutFrom c its, 2 ^ P.vars ∣ P.base
  | [], _, _, _, P, h => by simp [layoutFrom] at h
  | it :: rest, c, hp, hc, P, h => by
    simp only [layoutFrom, List.mem_cons] at h
    rw [List.pairwise_cons] at hp
    rcases h with rfl | h
    · exact hc it (List.mem_cons.mpr (Or.inl rfl))
    · refine layoutFrom_aligned rest (c + 2 ^ it.vars) hp.2 (fun it' hit' => ?_) P h
      exact Nat.dvd_add (hc it' (List.mem_cons.mpr (Or.inr hit')))
        (Nat.pow_dvd_pow 2 (hp.1 it' hit'))

/-- **What the placement gives each sub-cube**: an aligned base, at most `rowVars` variables, and
for the flat rows no instance variables and room for every row, for a block room for every
instance and template row. -/
theorem WordSys.placed_facts (S : WordSys) : ∀ P ∈ S.placed,
    2 ^ P.vars ∣ P.base ∧ P.vars ≤ S.rowVars ∧
      ((P.kind = .flat ∧ P.iv = 0 ∧ S.flat.length ≤ 2 ^ P.tv) ∨
        ∃ b, P.kind = .block b ∧ (S.blocks.getD b default).count ≤ 2 ^ P.iv ∧
          (S.blocks.getD b default).rows.length ≤ 2 ^ P.tv) := by
  intro P hP
  have hpw : S.plan.Pairwise (fun a b => b.vars ≤ a.vars) := by
    have := List.pairwise_mergeSort (le := fun a b : Item => decide (b.vars ≤ a.vars))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) S.items
    exact this.imp (fun h => of_decide_eq_true h)
  obtain ⟨it, hit, hk, htv, hiv, _, hend⟩ := layoutFrom_mem S.plan 0 P hP
  have hit' : it ∈ S.items := (List.mergeSort_perm _ _).mem_iff.mp hit
  have hsize : sizeSum S.plan ≤ 2 ^ S.rowVars := le_pow_ceilLog2 _
  refine ⟨layoutFrom_aligned S.plan 0 hpw (fun _ _ => Nat.dvd_zero _) P hP, ?_, ?_⟩
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  · rcases items_facts S it hit' with ⟨hkf, htf, hif⟩ | ⟨b, B, hkb, hB, htb, hib⟩
    · exact Or.inl ⟨hk.trans hkf, hiv.trans hif, htv ▸ htf ▸ le_pow_ceilLog2 _⟩
    · have hg : S.blocks.getD b default = B := by
        rw [List.getD_eq_getElem?_getD, hB]; rfl
      refine Or.inr ⟨b, hk.trans hkb, ?_, ?_⟩
      · rw [hg, hiv, hib]; exact le_pow_ceilLog2 _
      · rw [hg, htv, htb]; exact le_pow_ceilLog2 _

variable {F : Type} [LawfulCommRing F]

/-- **A system's step weight is the sum of its sub-cubes' closed forms**, for every system and
every outer point of `6 + rowVars` coordinates (`hr`, the coprocessor's draw). -/
theorem WordSys.weight_eq_items (S : WordSys) (sides r ρ : List F)
    (hr : r.length = 6 + S.rowVars) :
    S.weight sides r ρ =
      sumList (S.placed.map (S.itemAt sides (r.take 6) (r.drop 6) (ρ.take 6) (ρ.drop 6))) := by
  unfold WordSys.weight weightOf WordSys.entries
  rw [sumList_flatMap]
  apply sumList_map_congr
  intro P hP
  obtain ⟨hal, hvars, hkind⟩ := S.placed_facts P hP
  have hv : P.vars ≤ (r.drop 6).length := by rw [List.length_drop]; omega
  unfold WordSys.itemAt
  rcases hkind with ⟨hk, hiv, hf⟩ | ⟨b, hk, hc, hT⟩
  · rw [flat_eq S P _ _ _ _ _ hk hiv hf hv hal, hk]
  · rw [block_eq S P b _ _ _ _ _ hk hc hT hv hal, hk]

/-- **A system's constant offset is the sum of its sub-cubes' closed forms.** Who discharges the
hypotheses: `h2` the field; `hr` the outer point's length; `h64` at most 64 row variables
(`RowLayout` refuses more than 56). -/
theorem WordSys.constSum_eq_items (h2 : Char2 F) (S : WordSys) (sides r : List F)
    (hr : r.length = 6 + S.rowVars) (h64 : S.rowVars ≤ 64) :
    S.constSum sides r = sumList (S.placed.map (S.itemConstAt sides (r.take 6) (r.drop 6))) := by
  unfold WordSys.constSum constOf WordSys.consts
  rw [sumList_flatMap]
  apply sumList_map_congr
  intro P hP
  obtain ⟨hal, hvars, hkind⟩ := S.placed_facts P hP
  have hv : P.vars ≤ (r.drop 6).length := by rw [List.length_drop]; omega
  unfold WordSys.itemConstAt
  rcases hkind with ⟨hk, hiv, hf⟩ | ⟨b, hk, hc, hT⟩
  · rw [flatConst_eq S P _ _ _ hk hiv hf hv hal, hk]
  · have : P.iv ≤ 64 := by have : P.vars = P.tv + P.iv := rfl; omega
    rw [blockConst_eq h2 S P b _ _ _ hk hc hT hv hal this, hk]

end System

end Dsig.Verifier.WordRowsSpec
