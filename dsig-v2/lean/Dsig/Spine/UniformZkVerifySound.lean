import Dsig.Spine.BinPcsVerifySound
import Dsig.Compiler.UniformRowBlockSound
import Dsig.Compiler.SlabPiopSound
import Dsig.Piop.TwistZeroCheck
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.UniformZkVerifySound` — Composed `ZKU1` `UniformPlan` Verifier → `∃ w, SlabCircuit.Sat c pubIo w`

Connects `Dsig.Spine.BinPcsVerify.verify_opening_sound` (`[CWYZ26]` list-decoding + grinding),
`Dsig.Compiler.UniformRowBlockSound` (`eqVec` characteristic-2 multilinear equality tables),
`Dsig.Piop.Twist` (`mle_zero_count` + `sumcheck_sound_terms`), and `Dsig.Compiler.SlabCircuit`
(`SlabCircuit.Sat`, `UniformRowBlock.sat_iff_unrolled`) into an end-to-end knowledge-extraction
bridge for the hiding `ZKU1` `UniformPlan` verifier (`crates/dsig-binfield/src/pcs_uniform.rs`,
`crates/dsig-slab/src/zk.rs`):

1. **`UniformPlanSpec` (`J = 16` uniform masking rows + `dataRows` unmasked witness layout):**
   Models the exact table-index ↔ code-index rotation `((tableIdx % 2^rowBits) << f0) | (tableIdx >> rowBits)`,
   proves its bijection (`codeIndex_tableIndex`, `tableIndex_codeIndex`), defines the explicit
   unmasked witness projector `extractUniformWitness u P codeTable := slabTrace P (tableOfCodeOrder u codeTable)`,
   and proves mask invariance (`extractUniformWitness_mask_invariant`): perturbing any word in the
   `J = 16` uniform rows or per-row pad blocks leaves the extracted witness `w : Nat → BitVec 64`
   identically unchanged.
2. **Unconditional `GF(2^320)` `pubIoWords` and AND-row (`UniformRowBlock` + flat `andRows`)
   polynomial-identity soundness (`pubIoPoly_roots_le`, `andRow_zerocheck_sumcheck_sound`):**
   Embeds `a_r · b_r - c_r = 0` over `GF(2^320)` via `UniformRowBlockSound.eqVec` and proves via
   `mle_zero_count` + `sumcheck_sound_terms` that any witness failing a `UniformRowBlock` instance
   or flat `andRow` passes the zero-check + degree-3 sumcheck on at most `4 (rowVars + 6) / 2^320`
   of challenges `(τ, ρ)`, and any witness failing `pubIoWords` passes `pubIoPoly` on at most
   `(64 · |pubIo| - 1) / 2^320` of `γ ∈ GF(2^320)`.
3. **End-to-end knowledge-extraction theorem (`uniformZkVerify_sound_extracts_sat`,
   `uniformZkVerify_run_extracts_sat`):**
   Off the explicitly bounded bad coin/query event (combining `verify_opening_sound`'s `2^-openingBits`
   bound under `[CWYZ26]` + `¬ traceCollision` with the `GF(2^320)` AND-row sumcheck and `pubIo`
   Schwartz–Zippel bounds), any committed stage-0 table accepted by the `ZKU1` verifier projects
   via `extractUniformWitness` to an explicit `w : Nat → BitVec 64` satisfying `SlabCircuit.Sat c pubIo w`.
   Of the four parts of `Sat` this proves two, the public words and the AND rows. That the witness
   satisfies the multiplication rows and the lookups is assumed, in `Zku1ClaimBinding`: it is the
   soundness of their coprocessors, which is proved for each by itself (`Dsig.Spine.IntMulSound`,
   `Dsig.Piop.Twist`) and not composed here. For a circuit with neither the assumption is empty.
4. **Negative security teeth (`tooth_forged_pubio_or_broken_and_row_rejected`):**
   Concrete `SLBC` v2 circuit carrying `pubIoWords`, a `UniformRowBlock`, and a flat `andRow`,
   demonstrating rejection (with explicit rejecting coins and exact `deg / 2^320` bounds) for forged
   `pubIo`, broken `UniformRowBlock` rows, and broken flat `andRows`, alongside an honest witness.
-/

namespace Dsig.Spine.UniformZkVerifySound

set_option autoImplicit false
set_option exponentiation.threshold 1024

open Dsig.BinField Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Category (bit)
open Dsig.Spine Dsig.Spine.BinPcsVerify Dsig.Spine.BinPcsVerifySound
open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.BinPcsPlan
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabPiopSound
open Dsig.Compiler.UniformRowBlockSound

abbrev E := BinExt320

/-! ## 1. `UniformPlan` (`ZKU1`) Layout, Bijection & Mask-Invariant Witness Projection -/

/-- Minimum wholly uniform masking rows (`J = 16`) enforced by 128-bit `ZKU1` `UniformPlan`. -/
def uniformMinRows : Nat := 16

/-- Hiding `ZKU1` `UniformPlan` layout around a shipped `BinPcsPlan.Row`
(`crates/dsig-binfield/src/pcs_uniform.rs`). -/
structure UniformPlanSpec where
  row : Row
  uniformRows : Nat
  padBits : Nat
  deriving DecidableEq, Repr

namespace UniformPlanSpec

/-- First fold factor `f0 = folds[0]`. -/
def f0 (u : UniformPlanSpec) : Nat := u.row.folds.headD 0

/-- Total stage-0 rows `2^f0`. -/
def totalRows (u : UniformPlanSpec) : Nat := 2 ^ u.f0

/-- Number of unmasked data rows `2^f0 - uniformRows`. -/
def dataRows (u : UniformPlanSpec) : Nat := u.totalRows - u.uniformRows

/-- Log2 of words per row (`wordVars - f0`). -/
def rowBits (u : UniformPlanSpec) : Nat := u.row.shape.wordVars - u.f0

/-- Structural validity of a hiding `ZKU1` plan: a row whose opening statement holds
(`Row.OpeningSound`), `J ≥ 16` uniform rows
strictly fewer than `2^f0`, pad block strictly smaller than a row, and a row whose target admits
`GF(2^320)`, the field this analysis reads (`Target.fieldBits ≤ 320`). -/
def Valid (u : UniformPlanSpec) : Prop :=
  u.row.OpeningSound ∧
  u.f0 ≤ u.row.shape.wordVars ∧
  uniformMinRows ≤ u.uniformRows ∧
  u.uniformRows < u.totalRows ∧
  u.padBits < u.rowBits ∧
  u.row.target.fieldBits ≤ 320

/-- `UniformPlan::code_index`: move the row index `tableIdx / 2^rowBits` to the low `f0` bits. -/
def codeIndex (u : UniformPlanSpec) (tableIdx : Nat) : Nat :=
  (tableIdx % 2 ^ u.rowBits) * 2 ^ u.f0 + tableIdx / 2 ^ u.rowBits

/-- `UniformPlan::table_index`: inverse rotation restoring `(u << rowBits) | y`. -/
def tableIndex (u : UniformPlanSpec) (codeIdx : Nat) : Nat :=
  (codeIdx % 2 ^ u.f0) * 2 ^ u.rowBits + codeIdx / 2 ^ u.f0

/-- Whether a table word index lies in the `J = 16` uniform masking rows or a per-row pad block. -/
def isUniform (u : UniformPlanSpec) (tableIdx : Nat) : Bool :=
  decide (u.dataRows ≤ tableIdx / 2 ^ u.rowBits ∨ tableIdx % 2 ^ u.rowBits < 2 ^ u.padBits)

/-- Whether a table word index lies in the unmasked `dataRows` payload region. -/
def isDataWord (u : UniformPlanSpec) (tableIdx : Nat) : Bool := !u.isUniform tableIdx

theorem tableIndex_codeIndex (u : UniformPlanSpec) (hValid : u.Valid) (ti : Nat)
    (hti : ti < 2 ^ u.row.shape.wordVars) :
    u.tableIndex (u.codeIndex ti) = ti := by
  unfold tableIndex codeIndex
  have hsplit : u.rowBits + u.f0 = u.row.shape.wordVars := by
    unfold rowBits; have := hValid.2.1; omega
  have hpow : 2 ^ u.rowBits * 2 ^ u.f0 = 2 ^ u.row.shape.wordVars := by
    rw [← Nat.pow_add, hsplit]
  have hF : 0 < 2 ^ u.f0 := Nat.two_pow_pos _
  have hR : 0 < 2 ^ u.rowBits := Nat.two_pow_pos _
  have hq : ti / 2 ^ u.rowBits < 2 ^ u.f0 := by
    rw [← hpow] at hti
    exact Nat.div_lt_of_lt_mul hti
  have hmod : ((ti % 2 ^ u.rowBits) * 2 ^ u.f0 + ti / 2 ^ u.rowBits) % 2 ^ u.f0 =
      ti / 2 ^ u.rowBits := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have hdiv : ((ti % 2 ^ u.rowBits) * 2 ^ u.f0 + ti / 2 ^ u.rowBits) / 2 ^ u.f0 =
      ti % 2 ^ u.rowBits := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hF, Nat.div_eq_of_lt hq, Nat.zero_add]
  rw [hmod, hdiv]
  have := Nat.div_add_mod ti (2 ^ u.rowBits)
  rw [Nat.mul_comm] at this
  exact this

theorem codeIndex_tableIndex (u : UniformPlanSpec) (hValid : u.Valid) (ci : Nat)
    (hci : ci < 2 ^ u.row.shape.wordVars) :
    u.codeIndex (u.tableIndex ci) = ci := by
  unfold codeIndex tableIndex
  have hsplit : u.f0 + u.rowBits = u.row.shape.wordVars := by
    unfold rowBits; have := hValid.2.1; omega
  have hpow : 2 ^ u.f0 * 2 ^ u.rowBits = 2 ^ u.row.shape.wordVars := by
    rw [← Nat.pow_add, hsplit]
  have hR : 0 < 2 ^ u.rowBits := Nat.two_pow_pos _
  have hq : ci / 2 ^ u.f0 < 2 ^ u.rowBits := by
    rw [← hpow] at hci
    exact Nat.div_lt_of_lt_mul hci
  have hmod : ((ci % 2 ^ u.f0) * 2 ^ u.rowBits + ci / 2 ^ u.f0) % 2 ^ u.rowBits =
      ci / 2 ^ u.f0 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have hdiv : ((ci % 2 ^ u.f0) * 2 ^ u.rowBits + ci / 2 ^ u.f0) / 2 ^ u.rowBits =
      ci % 2 ^ u.f0 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hq, Nat.zero_add]
  rw [hmod, hdiv]
  have := Nat.div_add_mod ci (2 ^ u.f0)
  rw [Nat.mul_comm] at this
  exact this

end UniformPlanSpec

/-- Read a stage-0 committed code-order table in logical table-index order. -/
def tableOfCodeOrder (u : UniformPlanSpec) (codeTable : Nat → GF2_64) : Nat → GF2_64 :=
  fun ti => codeTable (u.codeIndex ti)

/-- **Explicit `ZKU1` witness extractor:** projects a committed stage-0 table `codeTable` onto
the `SlabCircuit` word trace `w : Nat → BitVec 64` by reading the unmasked `dataRows` positions
designated by `P : SlabPlan`. -/
def extractUniformWitness (u : UniformPlanSpec) (P : SlabPlan) (codeTable : Nat → GF2_64) :
    Nat → BitVec 64 :=
  slabTrace P (tableOfCodeOrder u codeTable)

/-- Every witness word bit of `P` sits inside the unmasked `dataRows` region of `u`. -/
def DataRegionPlan (u : UniformPlanSpec) (P : SlabPlan) (numWords : Nat) : Prop :=
  ∀ i, i < numWords → ∀ b, b < 64 → u.isDataWord (P.wordPos i b / 64) = true

/-- **Mask invariance:** changing `codeTable` arbitrarily on any uniform masking row (`J = 16`)
or per-row pad block leaves every extracted witness word `< numWords` identically unchanged! -/
theorem extractUniformWitness_mask_invariant (u : UniformPlanSpec) (P : SlabPlan) (numWords : Nat)
    (hData : DataRegionPlan u P numWords) (t₁ t₂ : Nat → GF2_64)
    (hSameData : ∀ ti, u.isDataWord ti = true → t₁ (u.codeIndex ti) = t₂ (u.codeIndex ti)) :
    ∀ i, i < numWords →
      extractUniformWitness u P t₁ i = extractUniformWitness u P t₂ i := by
  intro i hi
  unfold extractUniformWitness slabTrace tableBit tableOfCodeOrder
  congr 1
  apply natOfBits_congr 64
  intro b hb
  rw [hSameData (P.wordPos i b / 64) (hData i hi b hb)]

/-! ## 2. Characteristic-2 `GF(2^320)` AND-Row & `pubIoWords` Polynomial Identities -/

theorem char2_binExt320 : Char2 E := Dsig.Spine.BinPcsVerify.add_self one

theorem bit_eq_zero_iff (b : Bool) : (bit b : E) = zero ↔ b = false := by
  cases b
  · simp [bit]
  · simp [bit, LawfulIntegralDomain.zero_ne_one.symm]

theorem bit_and_eq_mul (a b : Bool) : (bit (a && b) : E) = mul (bit a) (bit b) := by
  cases a <;> cases b <;> simp [bit, zero_mul, mul_zero, one_mul]

theorem bit_xor_eq_add (a b : Bool) : (bit (a ^^ b) : E) = add (bit a) (bit b) := by
  cases a <;> cases b <;> simp [bit, zero_add, add_zero, Dsig.Spine.BinPcsVerify.add_self]

theorem sub_eq_add_binExt (a b : E) : sub a b = add a b := by
  rw [sub_eq_add_neg, Dsig.Spine.BinPcsVerify.neg_eq]

/-- `r`-th constraint of `c.allAndRows` (unrolled `UniformRowBlock` rows ++ flat `andRows`),
defaulting to the trivial satisfied zero row past the end. -/
def andRowAt (c : SlabCircuit) (r : Nat) : SlabAndRow :=
  c.allAndRows.getD r ⟨SlabLin.zero, SlabLin.zero, SlabLin.zero⟩

/-- Bit-level `GF(2^320)` AND-row operands at packed `(rowIdx = idx / 64, bitIdx = idx % 64)`. -/
def andATab (c : SlabCircuit) (w : Nat → BitVec 64) (idx : Nat) : E :=
  if idx / 64 < c.allAndRows.length then bit (((andRowAt c (idx / 64)).a.eval w).getLsbD (idx % 64))
  else zero

def andBTab (c : SlabCircuit) (w : Nat → BitVec 64) (idx : Nat) : E :=
  if idx / 64 < c.allAndRows.length then bit (((andRowAt c (idx / 64)).b.eval w).getLsbD (idx % 64))
  else zero

def andCTab (c : SlabCircuit) (w : Nat → BitVec 64) (idx : Nat) : E :=
  if idx / 64 < c.allAndRows.length then bit (((andRowAt c (idx / 64)).c.eval w).getLsbD (idx % 64))
  else zero

/-- Algebraic `GF(2^320)` AND-row defect `a_{r,j} · b_{r,j} - c_{r,j}` at `idx = 64 * r + j`. -/
def andDefectTab (c : SlabCircuit) (w : Nat → BitVec 64) (idx : Nat) : E :=
  sub (mul (andATab c w idx) (andBTab c w idx)) (andCTab c w idx)

/-- Exact equivalence: `andDefectTab` vanishes at all 64 bits of row `r` iff row `r` satisfies
`SlabAndRow.Sat`. -/
theorem andDefectTab_row_zero_iff (c : SlabCircuit) (w : Nat → BitVec 64)
    (r : Nat) (hr : r < c.allAndRows.length) :
    (∀ j, j < 64 → andDefectTab c w (64 * r + j) = zero) ↔ (c.allAndRows[r]'hr).Sat w := by
  have hrow : andRowAt c r = c.allAndRows[r]'hr := by
    unfold andRowAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  constructor
  · intro hall
    unfold SlabAndRow.Sat
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hd := hall j hj
    have hdiv : (64 * r + j) / 64 = r := by omega
    have hmod : (64 * r + j) % 64 = j := by omega
    unfold andDefectTab andATab andBTab andCTab at hd
    rw [hdiv, hmod] at hd
    simp only [hr, ↓reduceIte, hrow] at hd
    rw [sub_eq_add_binExt, ← bit_and_eq_mul, ← bit_xor_eq_add, bit_eq_zero_iff] at hd
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    exact hd
  · intro hsat j hj
    have hdiv : (64 * r + j) / 64 = r := by omega
    have hmod : (64 * r + j) % 64 = j := by omega
    unfold andDefectTab andATab andBTab andCTab
    rw [hdiv, hmod]
    simp only [hr, ↓reduceIte, hrow]
    rw [sub_eq_add_binExt, ← bit_and_eq_mul, ← bit_xor_eq_add, bit_eq_zero_iff]
    have hb := congrArg (fun v => v.getLsbD j) hsat
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
    exact hb

/-- If any flat `andRow` OR `UniformRowBlock` AND-row of `c` fails on `w`, then `andDefectTab`
is nonzero at some index `< 2^(rowVars + 6)`. -/
theorem exists_andDefect_nonzero_of_not_allAndSat (c : SlabCircuit) (w : Nat → BitVec 64)
    (rowVars : Nat) (hRows : c.allAndRows.length ≤ 2 ^ rowVars)
    (hbad : ¬ ∀ r ∈ c.allAndRows, r.Sat w) :
    ∃ idx, idx < 2 ^ (rowVars + 6) ∧ andDefectTab c w idx ≠ zero := by
  have hex : ∃ r, ∃ hr : r < c.allAndRows.length, ¬ (c.allAndRows[r]'hr).Sat w := by
    refine Classical.byContradiction fun hno => hbad fun row hmem => ?_
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hmem
    exact Classical.byContradiction fun hns => hno ⟨r, hr, hns⟩
  obtain ⟨r, hr, hns⟩ := hex
  have hnb : ∃ j, j < 64 ∧ andDefectTab c w (64 * r + j) ≠ zero := by
    refine Classical.byContradiction fun hno => hns ?_
    exact (andDefectTab_row_zero_iff c w r hr).mp fun j hj =>
      Classical.byContradiction fun hne => hno ⟨j, hj, hne⟩
  obtain ⟨j, hj, hne⟩ := hnb
  refine ⟨64 * r + j, ?_, hne⟩
  rw [Nat.pow_add]
  have h64 : (2 : Nat) ^ 6 = 64 := by decide
  rw [h64]
  omega

/-- The `GF(2^320)` AND-row zero-check sumcheck summand `eqVec τ · (a · b - c)`. -/
def andSumcheckTerms (c : SlabCircuit) (w : Nat → BitVec 64) (τ : List E) : List (Term E) :=
  [(one, [Factor.full (eqVec τ), Factor.full (andATab c w), Factor.full (andBTab c w)]),
   (neg one, [Factor.full (eqVec τ), Factor.full (andCTab c w)])]

theorem andSumcheckTerms_valid (c : SlabCircuit) (w : Nat → BitVec 64) (τ : List E) :
    TermsValid (andSumcheckTerms c w τ) := by
  intro t ht f hf
  simp only [andSumcheckTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false] at hf;
     rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _)

theorem andSumcheckTerms_deg_le_3 (c : SlabCircuit) (w : Nat → BitVec 64) (τ : List E) :
    ∀ t ∈ andSumcheckTerms c w τ, ∀ i, termDeg t i ≤ 3 := by
  intro t ht i
  simp only [andSumcheckTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> simp [termDeg, Factor.full]

/-- **Zero-check identity via `UniformRowBlockSound.eqVec_eq_eqTab`:**
the hypercube sum of `andSumcheckTerms` equals the multilinear extension of `andDefectTab` at `τ`. -/
theorem cubeSum_andSumcheckTerms_eq_mle (c : SlabCircuit) (w : Nat → BitVec 64)
    (τ : List E) :
    cubeSum (andSumcheckTerms c w τ) τ.length = Dsig.Piop.Twist.mle (andDefectTab c w) τ := by
  rw [← sum_eq_mul_eq_mle]
  unfold cubeSum
  apply sumTo_congr
  intro x _
  rw [← eqVec_eq_eqTab char2_binExt320 τ x]
  simp only [andSumcheckTerms, evalTerms, prodAt, Factor.full, andDefectTab,
    Dsig.Spine.BinPcsVerify.neg_eq, sub_eq_add_binExt]
  field_alg

/-- Verifier acceptance of the `GF(2^320)` AND-row zero-check + degree-3 sumcheck at `(τ, ρ)`,
checked against the terminal evaluations `evalMle (andSumcheckTerms c w τ) ρ`. -/
def andSumcheckAccepts (c : SlabCircuit) (w : Nat → BitVec 64)
    (andP : List E → List E → UniPoly E) (τ ρ : List E) : Bool :=
  decide (scRun (andP τ) (fun _ => 3) [] zero ρ = some (evalMle (andSumcheckTerms c w τ) ρ))

/-- **Soundness of the `GF(2^320)` AND-row zero-check + sumcheck (`andRow_zerocheck_sumcheck_sound`):**
if ANY flat `andRow` OR `UniformRowBlock` row of `c` fails on `w`, then across all challenge pairs
`(τ, ρ) ∈ E^(rowVars + 6) × E^(rowVars + 6)` the degree-3 sumcheck accepts on at most a
`4 · (rowVars + 6) / 2^320` fraction! -/
theorem andRow_zerocheck_sumcheck_sound (c : SlabCircuit) (w : Nat → BitVec 64)
    (rowVars : Nat) (hRows : c.allAndRows.length ≤ 2 ^ rowVars)
    (hbad : ¬ ∀ r ∈ c.allAndRows, r.Sat w)
    (andP : List E → List E → UniPoly E) :
    let S := BinExt320.elems
    let N := rowVars + 6
    let ST := tuples S N
    ((coinPairs ST ST).filter fun p => andSumcheckAccepts c w andP p.1 p.2).length * 2 ^ 320 ≤
      (4 * N) * (coinPairs ST ST).length := by
  intro S N ST
  have hSlen : S.length = 2 ^ 320 := BinExt320.length_elems
  have hSTlen : ST.length = S.length ^ N := length_tuples_eq S N
  have hne := exists_andDefect_nonzero_of_not_allAndSat c w rowVars hRows hbad
  have hzero := mle_zero_count S BinExt320.nodup_elems (andDefectTab c w) N hne
  let badTau : List E → Bool := fun τ => decide (Dsig.Piop.Twist.mle (andDefectTab c w) τ = zero)
  have hTwo := two_stage_weighted_le ST ST badTau
    (fun p => andSumcheckAccepts c w andP p.1 p.2)
    ((ST.filter badTau).length) (3 * N) S.length (Nat.le_refl _) (fun τ hτ hgood => by
      have hτlen : τ.length = N := mem_tuples_length S N τ hτ
      have hnz : zero ≠ cubeSum (andSumcheckTerms c w τ) N := by
        rw [← hτlen, cubeSum_andSumcheckTerms_eq_mle]
        intro heq
        have htr : badTau τ = true := decide_eq_true heq.symm
        rw [hgood] at htr
        exact absurd htr (by decide)
      have hsc := sumcheck_sound_terms S BinExt320.nodup_elems N (andSumcheckTerms c w τ)
        (andSumcheckTerms_valid c w τ) (fun _ => 3) (andSumcheckTerms_deg_le_3 c w τ)
        (andP τ) zero hnz
      rw [degSum_const _ 3 N 0 (fun _ _ => rfl), Nat.mul_comm N 3, ← hSTlen] at hsc
      exact hsc)
  rw [length_coinPairs, ← hSlen]
  have h1 : (ST.filter badTau).length * S.length ≤ N * ST.length := by
    rw [hSTlen]; exact hzero
  calc ((coinPairs ST ST).filter fun p => andSumcheckAccepts c w andP p.1 p.2).length * S.length
      ≤ ((ST.filter badTau).length * S.length + ST.length * (3 * N)) * ST.length := hTwo
    _ ≤ (N * ST.length + ST.length * (3 * N)) * ST.length :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right h1 _)
    _ = (4 * N) * (ST.length * ST.length) := by
        rw [Nat.mul_comm ST.length (3 * N), ← Nat.add_mul,
          show N + 3 * N = 4 * N by omega, Nat.mul_assoc]

/-! ### `pubIoWords` bit-level polynomial identity check over `GF(2^320)` -/

/-- Bitwise `pubIo` defect vector of length `64 * pubIo.length`. -/
def pubIoDefectList (c : SlabCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) : List E :=
  (List.range pubIo.length).flatMap fun k =>
    (List.range 64).map fun j =>
      sub (bit ((w (c.pubIoWords.getD k 0)).getLsbD j)) (bit ((pubIo.getD k 0#64).getLsbD j))

/-- Public-I/O polynomial identity `Σ_{k, j} γ^(64 k + j) (bit(w(pubIoWords[k]), j) - bit(pubIo[k], j))`. -/
def pubIoPoly (c : SlabCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (γ : E) : E :=
  rlc γ (pubIoDefectList c pubIo w)

theorem pubIoDefectList_length (c : SlabCircuit) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) :
    (pubIoDefectList c pubIo w).length = pubIo.length * 64 := by
  unfold pubIoDefectList
  have hgo : ∀ (l : List Nat),
      (l.flatMap fun k => (List.range 64).map fun j =>
        (sub (bit ((w (c.pubIoWords.getD k 0)).getLsbD j))
          (bit ((pubIo.getD k 0#64).getLsbD j)) : E)).length = l.length * 64 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
        List.length_cons, Nat.succ_mul]
      omega
  rw [hgo, List.length_range]

/-- **Soundness of `pubIoPoly` (`pubIoPoly_roots_le`):** if `w` violates ANY public I/O pin
`w (c.pubIoWords[k]) = pubIo[k]`, then `pubIoPoly c pubIo w γ = 0` for at most
`pubIo.length * 64 - 1` challenges `γ ∈ BinExt320.elems`! -/
theorem pubIoPoly_roots_le (c : SlabCircuit) (pubIo : List (BitVec 64))
    (hlen : pubIo.length = c.pubIoWords.length) (w : Nat → BitVec 64)
    (hbad : ¬ ∀ (k : Nat) (hk : k < pubIo.length) (hkw : k < c.pubIoWords.length),
      w (c.pubIoWords[k]'hkw) = pubIo[k]'hk) :
    (BinExt320.elems.filter fun γ => decide (pubIoPoly c pubIo w γ = zero)).length ≤
      pubIo.length * 64 - 1 := by
  have hex : ∃ k, ∃ hk : k < pubIo.length, ∃ hkw : k < c.pubIoWords.length,
      w (c.pubIoWords[k]'hkw) ≠ pubIo[k]'hk := by
    refine Classical.byContradiction fun hno => hbad fun k hk hkw => ?_
    exact Classical.byContradiction fun hne => hno ⟨k, hk, hkw, hne⟩
  obtain ⟨k, hk, hkw, hneWord⟩ := hex
  have hneBit : ∃ j, j < 64 ∧ (w (c.pubIoWords[k]'hkw)).getLsbD j ≠ (pubIo[k]'hk).getLsbD j := by
    refine Classical.byContradiction fun hno => hneWord ?_
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    exact Classical.byContradiction fun hne => hno ⟨j, hj, hne⟩
  obtain ⟨j, hj, hjb⟩ := hneBit
  have hgetW : c.pubIoWords.getD k 0 = c.pubIoWords[k]'hkw := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkw, Option.getD_some]
  have hgetP : pubIo.getD k 0#64 = pubIo[k]'hk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have hnzMem : ∃ x ∈ pubIoDefectList c pubIo w, x ≠ zero := by
    refine ⟨sub (bit ((w (c.pubIoWords.getD k 0)).getLsbD j))
        (bit ((pubIo.getD k 0#64).getLsbD j)), ?_, ?_⟩
    · unfold pubIoDefectList
      exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
    · rw [hgetW, hgetP]
      intro hz
      have heq := eq_of_sub_eq_zero hz
      exact hjb (bit_inj heq)
  have hpos : 0 < pubIo.length * 64 := by omega
  exact schwartzZippel_roots_le_deg (pubIo.length * 64 - 1) ⟨pubIoDefectList c pubIo w⟩
    BinExt320.elems BinExt320.nodup_elems
    (by show (pubIoDefectList c pubIo w).length ≤ pubIo.length * 64 - 1 + 1
        rw [pubIoDefectList_length]; omega)
    hnzMem

/-! ## 3. Composed `ZKU1` `UniformPlan` Verifier → `∃ w, SlabCircuit.Sat c pubIo w` Bridge -/

/-- Exact `ZKU1` `UniformPlan` statement-and-opening soundness bound:
`2^-openingBits` (`verify_opening_sound` under `[CWYZ26]` + grinding) plus the `GF(2^320)`
Schwartz–Zippel + degree-3 AND-row sumcheck + `pubIoWords` bound across `l` close stage-0 tables. -/
def zku1SoundnessBound (r : Row) (l pubIoLen rowVars : Nat) : Frac :=
  Frac.twoNeg r.openingBits +
    ⟨l * (pubIoLen * 64 + 4 * (rowVars + 6)), 2 ^ 320, Nat.two_pow_pos 320⟩

/-- Statement-level coins `(γ, (τ, ρ))` drawn after committing to the stage-0 `UniformPlan` root. -/
abbrev Zku1StmtCoin := E × (List E × List E)

/-- Opening-level coins `(powWord, ((η, α), (rs, qIdx)))` of `BinPcsVerify.verify_opening_sound`. -/
abbrev Zku1OpenCoin := Nat × ((E × E) × (List (E × E) × List Nat))

/-- Joint finite coin space `AllStmt × AllOpen` for the composed `ZKU1` verifier. -/
noncomputable def zku1CoinSpace (r : Row) (N rowVars : Nat) : List (Zku1StmtCoin × Zku1OpenCoin) :=
  let S := BinExt320.elems
  let ST := tuples S (rowVars + 6)
  let AllStmt := coinPairs S (coinPairs ST ST)
  let AllOpen := coinPairs (List.range (N * 2 ^ r.powBits))
    (coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) r.shape.wordVars)
        (words r.shape.numFibers r.shape.queries)))
  coinPairs AllStmt AllOpen

/-- The `BinPcs` PoW + opening predicate at row `r`, matching `verify_opening_sound`. -/
def binPcsPowAccepts (r : Row) (root : Bytes) (claims : List (Claim E)) (pf : Proof)
    (cOpen : Zku1OpenCoin) : Bool :=
  (cOpen.1 % 2 ^ r.powBits == 0) &&
    binPcsVerifyAt bin320 r.shape claims none (laneEvalsOf pf) (ringPOf r claims none pf) (finalOf pf)
      (finalEvalOf r.finalVars) (wEvalOf claims) (baseFoldOf (.turboShake r.target.digestBytes) r root pf)
      cOpen.2.1.1 cOpen.2.1.2 cOpen.2.2.1 cOpen.2.2.2

/-- The composed `ZKU1` verifier predicate at adaptive statement coins `cStmt = (γ, (τ, ρ))` and
opening coins `cOpen`: checks the `pubIoWords` polynomial identity (`pubIoEval γ = 0`), the
`GF(2^320)` AND-row degree-3 sumcheck (`scRun ... = some (andTermEval τ ρ)`), AND the `UniformPlan`
`BinPcs` PoW + opening (`binPcsPowAccepts`). -/
def zku1VerifyAt (u : UniformPlanSpec) (root : Bytes)
    (claimsOf : Zku1StmtCoin → List (Claim E))
    (pfOf : Zku1StmtCoin → Proof)
    (andP : List E → List E → UniPoly E)
    (pubIoEval : E → E)
    (andTermEval : List E → List E → E)
    (c : Zku1StmtCoin × Zku1OpenCoin) : Bool :=
  decide (pubIoEval c.1.1 = zero) &&
    decide (scRun (andP c.1.2.1) (fun _ => 3) [] zero c.1.2.2 = some (andTermEval c.1.2.1 c.1.2.2)) &&
    binPcsPowAccepts u.row root (claimsOf c.1) (pfOf c.1) c.2

/-- **Claim-to-table binding contract for `ZKU1` (`Zku1ClaimBinding`):**
whenever all opening claims `claimsOf cStmt` hold on a committed stage-0 table `codeTable`, the
extracted unmasked witness `w := extractUniformWitness u P codeTable` agrees with the verifier's
terminal `pubIo` and AND-row sumcheck evaluations AND satisfies the auxiliary `IntMul`/`Shout`
coprocessor clauses (which hold vacuously when `c.mulRows = [] ∧ c.allShoutReads = []`). -/
def Zku1ClaimBinding (u : UniformPlanSpec) (c : SlabCircuit) (P : SlabPlan)
    (pubIo : List (BitVec 64))
    (claimsOf : Zku1StmtCoin → List (Claim E))
    (pubIoEval : E → E)
    (andTermEval : List E → List E → E) : Prop :=
  ∀ (cStmt : Zku1StmtCoin) (codeTable : Nat → GF2_64),
    (∀ cl ∈ claimsOf cStmt, cl.Holds (committedBitTable codeTable)) →
      let w := extractUniformWitness u P codeTable
      pubIoEval cStmt.1 = pubIoPoly c pubIo w cStmt.1 ∧
      andTermEval cStmt.2.1 cStmt.2.2 = evalMle (andSumcheckTerms c w cStmt.2.1) cStmt.2.2 ∧
      (∀ r ∈ c.mulRows, r.Sat w) ∧
      (∀ rd ∈ c.allShoutReads, rd.Sat c.shoutTables w)

private theorem pair_filter_fst_le {A B : Type} (S₁ : List A) (S₂ : List B) (p : A → Bool)
    (q : A × B → Bool) (h : ∀ x ∈ coinPairs S₁ S₂, q x = true → p x.1 = true) :
    ((coinPairs S₁ S₂).filter q).length ≤ (S₁.filter p).length * S₂.length := by
  have h1 : ((coinPairs S₁ S₂).filter q).length ≤
      ((coinPairs S₁ S₂).filter fun x => p x.1 && true).length :=
    length_filter_mono _ _ _ fun x hx hqx => by
      simpa only [Bool.and_true] using h x hx hqx
  have h2 := pow_query_product_count S₁ S₂ p (fun _ => true)
  have htrue : S₂.filter (fun _ => true) = S₂ := List.filter_eq_self.mpr fun _ _ => rfl
  rw [htrue] at h2
  omega

private theorem zku1_frac_combine (AccLen B1 L1 L2 D2 Q M_err : Nat)
    (hTwo : AccLen * D2 ≤ (B1 * D2 + L1 * 1) * L2)
    (hB1Q : B1 * Q ≤ M_err * L1) :
    AccLen * (D2 * Q) ≤ (1 * Q + M_err * D2) * (L1 * L2) := by
  calc AccLen * (D2 * Q)
      = (AccLen * D2) * Q := by ac_rfl
    _ ≤ ((B1 * D2 + L1 * 1) * L2) * Q := Nat.mul_le_mul_right Q hTwo
    _ = ((B1 * Q) * D2 + 1 * Q * L1) * L2 := by
        simp only [Nat.add_mul, Nat.mul_one, Nat.one_mul]; ac_rfl
    _ ≤ ((M_err * L1) * D2 + 1 * Q * L1) * L2 :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right D2 hB1Q) _)
    _ = (1 * Q + M_err * D2) * (L1 * L2) := by
        simp only [Nat.add_mul]; ac_rfl

private theorem zku1_ofDiv_le (AccLen B1 L L1 L2 k Q M_err : Nat)
    (hLeq : L = L1 * L2) (hL : 0 < L) (hQ : 0 < Q)
    (hTwo : AccLen * 2 ^ k ≤ (B1 * 2 ^ k + L1 * 1) * L2)
    (hB1Q : B1 * Q ≤ M_err * L1) :
    Frac.ofDiv AccLen L ≤ Frac.twoNeg k + ⟨M_err, Q, hQ⟩ := by
  have hdiv : Frac.ofDiv AccLen L = ⟨AccLen, L, hL⟩ := by
    unfold Frac.ofDiv; split
    · rfl
    · next h => exact absurd hL h
  rw [hdiv, Frac.le_def]
  unfold Frac.twoNeg
  show AccLen * (2 ^ k * Q) ≤ (1 * Q + M_err * 2 ^ k) * L
  rw [hLeq]
  exact zku1_frac_combine AccLen B1 L1 L2 (2 ^ k) Q M_err hTwo hB1Q

private theorem zku1_and_lift (A K SL P2 Q R P : Nat)
    (hsub : A ≤ SL * K) (hsc : K * Q ≤ R * P2) :
    A * Q ≤ (P + R) * (SL * P2) := by
  calc A * Q
      ≤ (SL * K) * Q := Nat.mul_le_mul_right Q hsub
    _ = SL * (K * Q) := Nat.mul_assoc SL K Q
    _ ≤ SL * (R * P2) := Nat.mul_le_mul_left SL hsc
    _ = R * (SL * P2) := by ac_rfl
    _ ≤ (P + R) * (SL * P2) := Nat.mul_le_mul_right _ (Nat.le_add_left R P)

private theorem pair_filter_snd_le {A B : Type} (S₁ : List A) (S₂ : List B) (p : B → Bool)
    (q : A × B → Bool) (h : ∀ x ∈ coinPairs S₁ S₂, q x = true → p x.2 = true) :
    ((coinPairs S₁ S₂).filter q).length ≤ S₁.length * (S₂.filter p).length := by
  have h1 : ((coinPairs S₁ S₂).filter q).length ≤
      ((coinPairs S₁ S₂).filter fun x => true && p x.2).length :=
    length_filter_mono _ _ _ fun x hx hqx => by
      simpa only [Bool.true_and] using h x hx hqx
  have h2 := pow_query_product_count S₁ S₂ (fun _ => true) p
  have htrue : S₁.filter (fun _ => true) = S₁ := List.filter_eq_self.mpr fun _ _ => rfl
  rw [htrue] at h2
  omega

section Zku1Bridge

variable (u : UniformPlanSpec) (hValid : u.Valid)
  (c : SlabCircuit) (P : SlabPlan) (pubIo : List (BitVec 64))
  (hPubLen : pubIo.length = c.pubIoWords.length)
  (rowVars : Nat) (hRows : c.allAndRows.length ≤ 2 ^ rowVars)
  (root : Bytes) (N : Nat) (hN : 0 < N)
  (claimsOf : Zku1StmtCoin → List (Claim E))
  (pfOf : Zku1StmtCoin → Proof)
  (andP : List E → List E → UniPoly E)
  (pubIoEval : E → E)
  (andTermEval : List E → List E → E)
  (hK : ∀ cStmt, (claimsOf cStmt).length ≤ Row.maxClaims)
  (hclLen : ∀ cStmt, ∀ cl ∈ claimsOf cStmt, cl.1.length = 6 + u.row.shape.wordVars)
  (hBind : Zku1ClaimBinding u c P pubIo claimsOf pubIoEval andTermEval)
  (traceCollision : Prop) (hnocoll : ¬ traceCollision)
  (members : List (BinPcsMember bin320))
  (hhonest : ∀ cStmt, ∀ m ∈ members,
    m.Honest u.row.shape (claimsOf cStmt) none (finalEvalOf u.row.finalVars) (wEvalOf (claimsOf cStmt)))
  (hbf : ∀ cStmt η α, CWYZ26_AffineBaseFoldSound bin320 u.row.shape
    (baseFoldOf (.turboShake u.row.target.digestBytes) u.row root (pfOf cStmt) η α) (members.map BinPcsMember.trueFinal) traceCollision)

include hValid hPubLen hRows hN hK hclLen hBind hnocoll hhonest hbf in
/-- **Composed `ZKU1` unsoundness bound (`uniformZkVerify_unsat_prob_le`):**
if NO committed stage-0 table in the `[CWYZ26]` list `members` projects via `extractUniformWitness`
to a witness satisfying `c.Sat pubIo`, and no Merkle/sponge `traceCollision` occurs, then the
`ZKU1` verifier accepts on at most `zku1SoundnessBound u.row members.length pubIo.length rowVars`
of the joint statement-and-opening coin space `zku1CoinSpace u.row N rowVars`! -/
theorem uniformZkVerify_unsat_prob_le
    (hUnsat : ∀ m ∈ members, ¬ c.Sat pubIo (extractUniformWitness u P m.wTable)) :
    let AllZku1 := zku1CoinSpace u.row N rowVars
    let acc := AllZku1.filter (zku1VerifyAt u root claimsOf pfOf andP pubIoEval andTermEval)
    Frac.ofDiv acc.length AllZku1.length ≤
      zku1SoundnessBound u.row members.length pubIo.length rowVars := by
  intro AllZku1 acc
  let S := BinExt320.elems
  let ST := tuples S (rowVars + 6)
  let AllStmt := coinPairs S (coinPairs ST ST)
  let AllOpen := coinPairs (List.range (N * 2 ^ u.row.powBits))
    (coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) u.row.shape.wordVars)
        (words u.row.shape.numFibers u.row.shape.queries)))
  change Frac.ofDiv
      ((coinPairs AllStmt AllOpen).filter
        (zku1VerifyAt u root claimsOf pfOf andP pubIoEval andTermEval)).length
      (coinPairs AllStmt AllOpen).length ≤
    zku1SoundnessBound u.row members.length pubIo.length rowVars
  have hSlen : S.length = 2 ^ 320 := BinExt320.length_elems
  have hQpos : 0 < 2 ^ 320 := Nat.two_pow_pos 320
  have hSTpos : 0 < ST.length := by
    rw [length_tuples_eq, hSlen]; exact Nat.pow_pos hQpos
  have hStmtPos : 0 < AllStmt.length := by
    rw [length_coinPairs, length_coinPairs, hSlen]
    exact Nat.mul_pos hQpos (Nat.mul_pos hSTpos hSTpos)
  have hOpenPos : 0 < AllOpen.length := by
    change 0 < (coinPairs (List.range (N * 2 ^ u.row.powBits))
      (coinPairs (coinPairs S S)
        (coinPairs (tuples (coinPairs S S) u.row.shape.wordVars)
          (words u.row.shape.numFibers u.row.shape.queries)))).length
    rw [length_coinPairs, List.length_range, length_coinPairs, length_coinPairs, length_coinPairs,
      length_tuples_eq, length_words, length_coinPairs, hSlen]
    exact Nat.mul_pos (Nat.mul_pos hN (Nat.two_pow_pos _))
      (Nat.mul_pos (Nat.mul_pos hQpos hQpos)
        (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hQpos hQpos)) (Nat.pow_pos (Nat.two_pow_pos _))))
  have hAllPos : 0 < (coinPairs AllStmt AllOpen).length := by
    rw [length_coinPairs]; exact Nat.mul_pos hStmtPos hOpenPos
  -- Per-member bad statement event: auxiliary clauses hold, `pubIoPoly = 0`, AND `andSumcheckAccepts = true` on `w_m`.
  let auxOk : (Nat → BitVec 64) → Bool := fun w =>
    @decide ((∀ r ∈ c.mulRows, r.Sat w) ∧ (∀ rd ∈ c.allShoutReads, rd.Sat c.shoutTables w))
      (Classical.propDecidable _)
  let badStmtOf : (BinPcsMember bin320) → Zku1StmtCoin → Bool := fun m cs =>
    let w := extractUniformWitness u P m.wTable
    auxOk w && decide (pubIoPoly c pubIo w cs.1 = zero) &&
      andSumcheckAccepts c w andP cs.2.1 cs.2.2
  have hBadMember : ∀ m ∈ members,
      (AllStmt.filter (badStmtOf m)).length * 2 ^ 320 ≤
        (pubIo.length * 64 + 4 * (rowVars + 6)) * AllStmt.length := by
    intro m hm
    let w := extractUniformWitness u P m.wTable
    have hns : ¬ c.Sat pubIo w := hUnsat m hm
    by_cases hAux : (∀ r ∈ c.mulRows, r.Sat w) ∧ (∀ rd ∈ c.allShoutReads, rd.Sat c.shoutTables w)
    · by_cases hpubOk : ∀ (k : Nat) (hk : k < pubIo.length) (hkw : k < c.pubIoWords.length),
          w (c.pubIoWords[k]'hkw) = pubIo[k]'hk
      · have handBad : ¬ ∀ r ∈ c.allAndRows, r.Sat w := fun handOk =>
          hns ⟨hPubLen, hpubOk, handOk, hAux.1, hAux.2⟩
        have hsc := andRow_zerocheck_sumcheck_sound c w rowVars hRows handBad andP
        have hsub := pair_filter_snd_le S (coinPairs ST ST)
          (fun p => andSumcheckAccepts c w andP p.1 p.2) (badStmtOf m)
          (fun x _ hx => (Bool.and_eq_true _ _ |>.mp hx).2)
        have hlenEq : AllStmt.length = S.length * (coinPairs ST ST).length := length_coinPairs _ _
        rw [hlenEq]
        exact zku1_and_lift _ _ _ _ _ _ _ hsub hsc
      · have hpub := pubIoPoly_roots_le c pubIo hPubLen w hpubOk
        have hsub := pair_filter_fst_le S (coinPairs ST ST)
          (fun γ => decide (pubIoPoly c pubIo w γ = zero)) (badStmtOf m)
          (fun x _ hx => (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hx).1).2)
        have hlenEq : AllStmt.length = S.length * (coinPairs ST ST).length := length_coinPairs _ _
        rw [hlenEq, hSlen]
        have hle : pubIo.length * 64 - 1 ≤ pubIo.length * 64 + 4 * (rowVars + 6) := by omega
        generalize (coinPairs ST ST).length = P2 at hsub ⊢
        generalize (2 : Nat) ^ 320 = Q
        calc (AllStmt.filter (badStmtOf m)).length * Q
            ≤ ((S.filter fun γ => decide (pubIoPoly c pubIo w γ = zero)).length * P2) * Q :=
              Nat.mul_le_mul_right _ hsub
          _ ≤ ((pubIo.length * 64 - 1) * P2) * Q :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpub)
          _ ≤ ((pubIo.length * 64 + 4 * (rowVars + 6)) * P2) * Q :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
          _ = (pubIo.length * 64 + 4 * (rowVars + 6)) * (Q * P2) := by
              ac_rfl
    · have hempty : AllStmt.filter (badStmtOf m) = [] :=
        List.filter_eq_nil_iff.mpr fun cs _ hb => by
          have h1 := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hb).1).1
          exact hAux (@of_decide_eq_true _ (Classical.propDecidable _) h1)
      rw [hempty, List.length_nil, Nat.zero_mul]
      exact Nat.zero_le _
  let badStmtAll : Zku1StmtCoin → Bool := fun cs => members.any fun m => badStmtOf m cs
  have hBadAll : (AllStmt.filter badStmtAll).length * 2 ^ 320 ≤
      members.length * ((pubIo.length * 64 + 4 * (rowVars + 6)) * AllStmt.length) :=
    length_filter_any_mul_le AllStmt members badStmtOf (2 ^ 320)
      ((pubIo.length * 64 + 4 * (rowVars + 6)) * AllStmt.length) hBadMember
  -- For every good statement coin `cs` (`badStmtAll cs = false`), either the statement check fails
  -- immediately OR every `m ∈ members` fails some claim in `claimsOf cs`, so `verify_opening_sound`
  -- bounds the accepting opening coins by `2^-openingBits`!
  have hGoodOpen : ∀ cs ∈ AllStmt, badStmtAll cs = false →
      (AllOpen.filter fun cOpen =>
        zku1VerifyAt u root claimsOf pfOf andP pubIoEval andTermEval (cs, cOpen)).length *
          2 ^ u.row.openingBits ≤ 1 * AllOpen.length := by
    intro cs _ hgood
    by_cases hstmt :
        (decide (pubIoEval cs.1 = zero) &&
          decide (scRun (andP cs.2.1) (fun _ => 3) [] zero cs.2.2 = some (andTermEval cs.2.1 cs.2.2))) = true
    · have hfalseClaims : ∀ m ∈ members, ∃ cl ∈ claimsOf cs, ¬ cl.Holds (committedBitTable m.wTable) := by
        intro m hm
        refine Classical.byContradiction fun hno => ?_
        have hallCl : ∀ cl ∈ claimsOf cs, cl.Holds (committedBitTable m.wTable) := fun cl hcl =>
          Classical.byContradiction fun hnh => hno ⟨cl, hcl, hnh⟩
        obtain ⟨hPubEq, hAndEq, hMulOk, hShoutOk⟩ := hBind cs m.wTable hallCl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hstmt
        have hbm : badStmtOf m cs = true := by
          have ha : auxOk (extractUniformWitness u P m.wTable) = true :=
            @decide_eq_true _ (Classical.propDecidable _) ⟨hMulOk, hShoutOk⟩
          have hp : decide (pubIoPoly c pubIo (extractUniformWitness u P m.wTable) cs.1 = zero) = true :=
            decide_eq_true (by rw [← hPubEq]; exact hstmt.1)
          have hsc : andSumcheckAccepts c (extractUniformWitness u P m.wTable) andP cs.2.1 cs.2.2 = true :=
            decide_eq_true (by rw [← hAndEq]; exact hstmt.2)
          show auxOk (extractUniformWitness u P m.wTable) &&
            decide (pubIoPoly c pubIo (extractUniformWitness u P m.wTable) cs.1 = zero) &&
            andSumcheckAccepts c (extractUniformWitness u P m.wTable) andP cs.2.1 cs.2.2 = true
          rw [ha, hp, hsc]; rfl
        have hall : badStmtAll cs = true := List.any_eq_true.mpr ⟨m, hm, hbm⟩
        rw [hgood] at hall
        exact absurd hall (by decide)
      have hopen := verify_opening_sound (.turboShake u.row.target.digestBytes) u.row hValid.1 hValid.2.2.2.2.2 root (pfOf cs) N hN (claimsOf cs) (hK cs)
        (hclLen cs) traceCollision members (hhonest cs) (hbf cs) hfalseClaims hnocoll
      have hsub : (AllOpen.filter fun cOpen =>
            zku1VerifyAt u root claimsOf pfOf andP pubIoEval andTermEval (cs, cOpen)).length ≤
          (AllOpen.filter (binPcsPowAccepts u.row root (claimsOf cs) (pfOf cs))).length :=
        length_filter_mono _ _ _ fun cOpen _ hv =>
          (Bool.and_eq_true _ _ |>.mp hv).2
      have hopenPos : Frac.ofDiv
          (AllOpen.filter (binPcsPowAccepts u.row root (claimsOf cs) (pfOf cs))).length AllOpen.length =
          ⟨(AllOpen.filter (binPcsPowAccepts u.row root (claimsOf cs) (pfOf cs))).length,
            AllOpen.length, hOpenPos⟩ := by
        unfold Frac.ofDiv
        split
        · rfl
        · next h => exact absurd hOpenPos h
      change Frac.ofDiv
          (AllOpen.filter (binPcsPowAccepts u.row root (claimsOf cs) (pfOf cs))).length AllOpen.length ≤
        Frac.twoNeg u.row.openingBits at hopen
      rw [hopenPos, Frac.le_def] at hopen
      simp only [Frac.twoNeg] at hopen
      exact Nat.le_trans (Nat.mul_le_mul_right _ hsub) hopen
    · have hempty : AllOpen.filter (fun cOpen =>
          zku1VerifyAt u root claimsOf pfOf andP pubIoEval andTermEval (cs, cOpen)) = [] :=
        List.filter_eq_nil_iff.mpr fun cOpen _ hv =>
          hstmt (Bool.and_eq_true _ _ |>.mp hv).1
      rw [hempty, List.length_nil, Nat.zero_mul]
      exact Nat.zero_le _
  have hTwo := two_stage_weighted_le AllStmt AllOpen badStmtAll
    (zku1VerifyAt u root claimsOf pfOf andP pubIoEval andTermEval)
    ((AllStmt.filter badStmtAll).length) 1 (2 ^ u.row.openingBits) (Nat.le_refl _) hGoodOpen
  have hB1Q : (AllStmt.filter badStmtAll).length * 2 ^ 320 ≤
      (members.length * (pubIo.length * 64 + 4 * (rowVars + 6))) * AllStmt.length := by
    rw [Nat.mul_assoc]; exact hBadAll
  unfold zku1SoundnessBound
  exact zku1_ofDiv_le _ _ _ _ _ _ _ _ (length_coinPairs AllStmt AllOpen) hAllPos
    (Nat.two_pow_pos 320) hTwo hB1Q

include hValid hPubLen hRows hN hK hclLen hBind hnocoll hhonest hbf in
/-- **Master `ZKU1` Knowledge-Extraction Bridge (`uniformZkVerify_sound_extracts_sat`):**
off `zku1SoundnessBound` (`verify_opening_sound`'s `2^-openingBits` under `[CWYZ26]` + `¬ traceCollision`
plus the `GF(2^320)` AND-row sumcheck & `pubIoWords` bound), acceptance above `zku1SoundnessBound`
extracts an explicit stage-0 table `m ∈ members` whose unmasked `dataRows` projection
`w := extractUniformWitness u P m.wTable` satisfies **`SlabCircuit.Sat c pubIo w`**. -/
theorem uniformZkVerify_sound_extracts_sat
    (hAboveBound :
      let AllZku1 := zku1CoinSpace u.row N rowVars
      let acc := AllZku1.filter (zku1VerifyAt u root claimsOf pfOf andP pubIoEval andTermEval)
      zku1SoundnessBound u.row members.length pubIo.length rowVars <
        Frac.ofDiv acc.length AllZku1.length) :
    ∃ m ∈ members, c.Sat pubIo (extractUniformWitness u P m.wTable) := by
  refine Classical.byContradiction fun hno => ?_
  exact Frac.not_le_of_lt hAboveBound
    (uniformZkVerify_unsat_prob_le u hValid c P pubIo hPubLen rowVars hRows root N hN
      claimsOf pfOf andP pubIoEval andTermEval hK hclLen hBind traceCollision hnocoll members
      hhonest hbf fun m hm hsat => hno ⟨m, hm, hsat⟩)

include hValid hPubLen hRows hN hK hclLen hBind hnocoll hhonest hbf in
/-- Existential witness form `∃ w : Nat → BitVec 64, c.Sat pubIo w`. -/
theorem uniformZkVerify_sound_exists_sat
    (hAboveBound :
      let AllZku1 := zku1CoinSpace u.row N rowVars
      let acc := AllZku1.filter (zku1VerifyAt u root claimsOf pfOf andP pubIoEval andTermEval)
      zku1SoundnessBound u.row members.length pubIo.length rowVars <
        Frac.ofDiv acc.length AllZku1.length) :
    ∃ w : Nat → BitVec 64, c.Sat pubIo w :=
  let ⟨m, _, hsat⟩ := uniformZkVerify_sound_extracts_sat u hValid c P pubIo hPubLen rowVars hRows
    root N hN claimsOf pfOf andP pubIoEval andTermEval hK hclLen hBind traceCollision hnocoll
    members hhonest hbf hAboveBound
  ⟨extractUniformWitness u P m.wTable, hsat⟩

end Zku1Bridge

/-- Direct bridge from running `BinPcsVerify.verify (.turboShake u.row.target.digestBytes) u.row root claims pf t = .ok ()` to `binPcsPowAccepts`. -/
theorem verify_ok_implies_binPcsPowAccepts (u : UniformPlanSpec) (root : Bytes)
    (claims : List (Claim E)) (pf : Proof) (t : Transcript)
    (hok : BinPcsVerify.verify (.turboShake u.row.target.digestBytes) u.row root claims pf t = .ok ()) :
    let cn := BinPcsVerify.coins (.turboShake u.row.target.digestBytes) u.row root claims pf t
    binPcsPowAccepts u.row root claims pf (cn.powWord, ((cn.eta, cn.alpha), (cn.rs, cn.qIdx))) = true :=
  BinPcsVerify.verify_accept_binPcsVerifyAt (.turboShake u.row.target.digestBytes) u.row root claims pf t hok

/-! ## 4. Concrete `SLBC` v2 Negative Teeth & Non-Vacuity Witness -/

/-- Concrete `SLBC` v2 `SlabCircuit` with `pubIoWords := [0]`, one `UniformRowBlock` (`count = 2`,
template `w[3r] &&& w[3r+1] = w[3r+2]`), and one flat `andRow` (`w[6] &&& w[7] = w[8]`). -/
def toothBlock : UniformRowBlock where
  count := 2
  idxBase := 0
  refs := [.affine 0 3, .affine 1 3, .affine 2 3]
  templateAndRows := [⟨SlabLin.word 0, SlabLin.word 1, SlabLin.word 2⟩]
  templateShoutReads := []

def toothCircuit : SlabCircuit where
  numWords := 9
  pubIoWords := [0]
  andRows := [⟨SlabLin.word 6, SlabLin.word 7, SlabLin.word 8⟩]
  mulRows := []
  shoutTables := []
  shoutReads := []
  blocks := [toothBlock]

/-- Honest witness satisfying `toothCircuit` on `pubIo = [3#64]`:
block row 0: `3 & 5 = 1`; block row 1: `7 & 6 = 6`; flat row: `12 & 10 = 8`. -/
def toothHonestW : Nat → BitVec 64
  | 0 => 3#64 | 1 => 5#64 | 2 => 1#64
  | 3 => 7#64 | 4 => 6#64 | 5 => 6#64
  | 6 => 12#64 | 7 => 10#64 | 8 => 8#64
  | _ => 0#64

/-- Witness breaking `UniformRowBlock` instance `r = 1` (`7 & 6 = 6 ≠ 0`), while `r = 0`, flat row,
and `pubIo` all hold. -/
def toothBrokenBlockW : Nat → BitVec 64 := fun i => if i = 5 then 0#64 else toothHonestW i

/-- Witness breaking the flat `andRow` (`12 & 10 = 8 ≠ 0`), while the `UniformRowBlock` and `pubIo`
all hold. -/
def toothBrokenFlatW : Nat → BitVec 64 := fun i => if i = 8 then 0#64 else toothHonestW i

theorem toothCircuit_allAndRows_len : toothCircuit.allAndRows.length = 3 := by decide

theorem toothHonestW_sat : toothCircuit.Sat [3#64] toothHonestW := by
  rw [sat_iff_blocks]
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rw [List.mem_singleton.mp hb]
    intro r hr
    refine ⟨fun row hrow => ?_, fun rd hrd => by cases hrd⟩
    rw [List.mem_singleton.mp hrow]
    have hr' : r = 0 ∨ r = 1 := by simp [toothBlock] at hr; omega
    rcases hr' with rfl | rfl <;> (unfold SlabAndRow.Sat; decide)
  · intro r hr
    rw [List.mem_singleton.mp hr]
    unfold SlabAndRow.Sat
    decide
  · intro r hr; cases hr
  · intro rd hrd; cases hrd

/-- **Negative security tooth (`tooth_forged_pubio_or_broken_and_row_rejected`):**
on the concrete `SLBC` v2 circuit `toothCircuit` (`pubIoWords` + `UniformRowBlock` + flat `andRow`):
1. The honest witness satisfies `toothCircuit.Sat [3#64] toothHonestW` (non-vacuity!).
2. **Forged `pubIo` (`[4#64]` vs `w 0 = 3#64`)**: fails `toothCircuit.Sat [4#64]`, is rejected
   at `γ = 0`, and passes `pubIoPoly` on at most `63 / |BinExt320|` of `γ ∈ BinExt320`.
3. **Broken `UniformRowBlock` row (`r = 1`)**: fails `toothCircuit.Sat [3#64]`, has nonzero defect
   at `(r = 1, bit = 1)` (`idx = 65`), and passes the `GF(2^320)` zero-check + degree-3 sumcheck
   for ANY prover strategy `andP` on at most `32 / |BinExt320|` (`4 * (2 + 6) / 2^320`) of `(τ, ρ)`.
4. **Broken flat `andRow` (`r = 2`)**: fails `toothCircuit.Sat [3#64]`, has nonzero defect at
   `(r = 2, bit = 3)` (`idx = 131`), and passes the `GF(2^320)` zero-check + degree-3 sumcheck
   for ANY prover strategy `andP` on at most `32 / |BinExt320|` of `(τ, ρ)`. -/
theorem tooth_forged_pubio_or_broken_and_row_rejected (andP : List E → List E → UniPoly E) :
    let S := BinExt320.elems
    let ST := tuples S 8
    toothCircuit.Sat [3#64] toothHonestW ∧
    -- (a) Forged `pubIo`:
    (¬ toothCircuit.Sat [4#64] toothHonestW ∧
     pubIoPoly toothCircuit [4#64] toothHonestW zero ≠ zero ∧
     (S.filter fun γ => decide (pubIoPoly toothCircuit [4#64] toothHonestW γ = zero)).length ≤ 63) ∧
    -- (b) Broken `UniformRowBlock` AND-row:
    (¬ toothCircuit.Sat [3#64] toothBrokenBlockW ∧
     andDefectTab toothCircuit toothBrokenBlockW 65 ≠ zero ∧
     ((coinPairs ST ST).filter fun p =>
       andSumcheckAccepts toothCircuit toothBrokenBlockW andP p.1 p.2).length * 2 ^ 320 ≤
       32 * (coinPairs ST ST).length) ∧
    -- (c) Broken flat `andRow`:
    (¬ toothCircuit.Sat [3#64] toothBrokenFlatW ∧
     andDefectTab toothCircuit toothBrokenFlatW 131 ≠ zero ∧
     ((coinPairs ST ST).filter fun p =>
       andSumcheckAccepts toothCircuit toothBrokenFlatW andP p.1 p.2).length * 2 ^ 320 ≤
       32 * (coinPairs ST ST).length) := by
  intro S ST
  have hForgedNotSat : ¬ toothCircuit.Sat [4#64] toothHonestW := by
    intro hsat
    have hp := hsat.2.1 0 (by decide) (by decide)
    exact (by decide : toothHonestW 0 ≠ 4#64) hp
  have hForgedBadPub : ¬ ∀ (k : Nat) (hk : k < ([4#64] : List (BitVec 64)).length)
      (hkw : k < toothCircuit.pubIoWords.length),
      toothHonestW (toothCircuit.pubIoWords[k]'hkw) = ([4#64] : List (BitVec 64))[k]'hk := by
    intro hall
    exact (by decide : toothHonestW 0 ≠ 4#64) (hall 0 (by decide) (by decide))
  have hForgedZero : pubIoPoly toothCircuit [4#64] toothHonestW zero ≠ zero := by
    decide +kernel
  have hForgedRoots :
      (S.filter fun γ => decide (pubIoPoly toothCircuit [4#64] toothHonestW γ = zero)).length ≤ 63 :=
    pubIoPoly_roots_le toothCircuit [4#64] rfl toothHonestW hForgedBadPub
  have hBlockBadRow : ¬ ∀ r ∈ toothCircuit.allAndRows, r.Sat toothBrokenBlockW := by
    intro hall
    have hr1 : toothCircuit.allAndRows[1]'(by decide) ∈ toothCircuit.allAndRows :=
      List.getElem_mem (by decide)
    have hsat1 := hall _ hr1
    unfold SlabAndRow.Sat at hsat1
    revert hsat1
    decide
  have hBlockNotSat : ¬ toothCircuit.Sat [3#64] toothBrokenBlockW := fun h => hBlockBadRow h.2.2.1
  have hBlockDef65 : andDefectTab toothCircuit toothBrokenBlockW 65 ≠ zero := by decide +kernel
  have hBlockSc := andRow_zerocheck_sumcheck_sound toothCircuit toothBrokenBlockW 2
    (by decide) hBlockBadRow andP
  have hFlatBadRow : ¬ ∀ r ∈ toothCircuit.allAndRows, r.Sat toothBrokenFlatW := by
    intro hall
    have hr2 : toothCircuit.allAndRows[2]'(by decide) ∈ toothCircuit.allAndRows :=
      List.getElem_mem (by decide)
    have hsat2 := hall _ hr2
    unfold SlabAndRow.Sat at hsat2
    revert hsat2
    decide
  have hFlatNotSat : ¬ toothCircuit.Sat [3#64] toothBrokenFlatW := fun h => hFlatBadRow h.2.2.1
  have hFlatDef131 : andDefectTab toothCircuit toothBrokenFlatW 131 ≠ zero := by decide +kernel
  have hFlatSc := andRow_zerocheck_sumcheck_sound toothCircuit toothBrokenFlatW 2
    (by decide) hFlatBadRow andP
  exact ⟨toothHonestW_sat,
    ⟨hForgedNotSat, hForgedZero, hForgedRoots⟩,
    ⟨hBlockNotSat, hBlockDef65, hBlockSc⟩,
    ⟨hFlatNotSat, hFlatDef131, hFlatSc⟩⟩

#assert_std_axioms UniformPlanSpec.tableIndex_codeIndex UniformPlanSpec.codeIndex_tableIndex
  extractUniformWitness_mask_invariant andDefectTab_row_zero_iff
  cubeSum_andSumcheckTerms_eq_mle andRow_zerocheck_sumcheck_sound pubIoPoly_roots_le
  uniformZkVerify_unsat_prob_le uniformZkVerify_sound_extracts_sat
  uniformZkVerify_sound_exists_sat verify_ok_implies_binPcsPowAccepts
  toothHonestW_sat tooth_forged_pubio_or_broken_and_row_rejected

end Dsig.Spine.UniformZkVerifySound
