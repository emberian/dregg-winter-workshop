import Dsig.Spine.BinPcsVerifySound
import Dsig.Compiler.UniformRowBlockSound
import Dsig.Compiler.SlabPiopSound
import Dsig.Piop.TwistZeroCheck
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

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
   `uniformZkVerify_sound_exists_sat`):**
   When the joint acceptance fraction exceeds the bound (combining `verify_opening_sound`'s `2^-openingBits`
   bound under `[CWYZ26]` + `¬ traceCollision` with the `GF(2^320)` `pubIo` Schwartz–Zippel bound,
   the AND-row degree-3 sumcheck bound, the exponent-domain `IntMul` degree-2 sumcheck bound via
   `Dsig.Spine.IntMulExponent.mul_in_exponent_exact`, and the `SelfShout` lookup degree-2 sumcheck
   bound via `Dsig.Piop.Twist`), some member of the stage-0 list projects
   via `extractUniformWitness` to an explicit `w : Nat → BitVec 64` satisfying all four clauses of
   `SlabCircuit.Sat c pubIo w`. `Zku1ClaimBinding` binds only the four terminal polynomial/MLE
   evaluations to `extractUniformWitness` (and is established in general by
   `zku1ClaimBinding_of_witnessBitClaims` whenever `claimsOf` carries the witness bit claims).
4. **Negative security teeth (`tooth_forged_pubio_or_broken_and_row_rejected`,
   `tooth_broken_mul_or_shout_rejected`):**
   Concrete `SLBC` v2 circuits carrying `pubIoWords`, a `UniformRowBlock`, a flat `andRow`, a
   64×64→128-bit `mulRow`, and a `ShoutReadRow`, bounding acceptance of invalid witnesses
   (with exact `deg / 2^320` bounds) for forged `pubIo`, broken `UniformRowBlock` rows, broken
   flat `andRows`, broken `mulRows`, and broken `shoutReads`, alongside honest witnesses and a
   concrete `Zku1ClaimBinding` witness (`tooth_zku1ClaimBinding_witness`).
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

open Dsig.Emit.Duplex (Permutation)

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

theorem codeIndex_lt (u : UniformPlanSpec) (hf0 : u.f0 ≤ u.row.shape.wordVars)
    (ti : Nat) (hti : ti < 2 ^ u.row.shape.wordVars) :
    u.codeIndex ti < 2 ^ u.row.shape.wordVars := by
  unfold codeIndex
  have hsplit : u.rowBits + u.f0 = u.row.shape.wordVars := by
    unfold rowBits; omega
  have hpow : 2 ^ u.rowBits * 2 ^ u.f0 = 2 ^ u.row.shape.wordVars := by
    rw [← Nat.pow_add, hsplit]
  have hF : 0 < 2 ^ u.f0 := Nat.two_pow_pos _
  have hR : 0 < 2 ^ u.rowBits := Nat.two_pow_pos _
  have hq : ti / 2 ^ u.rowBits < 2 ^ u.f0 := by
    rw [← hpow] at hti
    exact Nat.div_lt_of_lt_mul hti
  have hm : ti % 2 ^ u.rowBits < 2 ^ u.rowBits := Nat.mod_lt _ hR
  have hmul : (ti % 2 ^ u.rowBits + 1) * 2 ^ u.f0 ≤ 2 ^ u.rowBits * 2 ^ u.f0 :=
    Nat.mul_le_mul_right _ hm
  rw [Nat.add_mul, Nat.one_mul, hpow] at hmul
  omega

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

/-! ### `mulRows` exponent-domain (`IntMulExponent`) zero-check + degree-2 sumcheck over `GF(2^320)` -/

/-- `r`-th 64×64→128-bit multiplication row of `c`, defaulting to the trivial zero row past the end. -/
def mulRowAt (c : SlabCircuit) (r : Nat) : SlabMul64Row :=
  c.mulRows.getD r ⟨SlabLin.zero, SlabLin.zero, SlabLin.zero, SlabLin.zero⟩

/-- Exponent-domain `GF(2^320)` multiplication defect `g^(lhs · rhs) - g^(lo + 2^64 · hi)` using
the certified primitive generator `bin320.generator` of order `2^320 - 1` (`IntMulExponent`). -/
def mulDefectTab (c : SlabCircuit) (w : Nat → BitVec 64) (idx : Nat) : E :=
  if idx < c.mulRows.length then
    let r := mulRowAt c idx
    sub (npow (npow bin320.generator (r.lhs.eval w).toNat) (r.rhs.eval w).toNat)
      (npow bin320.generator ((r.lo.eval w).toNat + 2 ^ 64 * (r.hi.eval w).toNat))
  else zero

private theorem u64_mul_lt_order320 (a b : BitVec 64) :
    a.toNat * b.toNat < Dsig.Compiler.SlabSum.order 320 := by
  have ha : a.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt a.isLt
  have hb : b.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt b.isLt
  have hprod : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul ha hb
  exact Nat.lt_of_le_of_lt hprod (by unfold Dsig.Compiler.SlabSum.order; decide)

private theorem u64_lohi_lt_order320 (lo hi : BitVec 64) :
    lo.toNat + 2 ^ 64 * hi.toNat < Dsig.Compiler.SlabSum.order 320 := by
  have hlo : lo.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt lo.isLt
  have hhi : hi.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt hi.isLt
  have hmul : 2 ^ 64 * hi.toNat ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ hhi
  have hsum : lo.toNat + 2 ^ 64 * hi.toNat ≤ (2 ^ 64 - 1) + 2 ^ 64 * (2 ^ 64 - 1) :=
    Nat.add_le_add hlo hmul
  exact Nat.lt_of_le_of_lt hsum (by unfold Dsig.Compiler.SlabSum.order; decide)

/-- Exact equivalence via `Dsig.Spine.IntMulExponent.mul_in_exponent_exact`:
`mulDefectTab c w r = 0` iff `c.mulRows[r]` is satisfied on `w`. -/
theorem mulDefectTab_zero_iff (c : SlabCircuit) (w : Nat → BitVec 64)
    (r : Nat) (hr : r < c.mulRows.length) :
    mulDefectTab c w r = zero ↔ (c.mulRows[r]'hr).Sat w := by
  have hrow : mulRowAt c r = c.mulRows[r]'hr := by
    unfold mulRowAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  unfold mulDefectTab SlabMul64Row.Sat
  simp only [hr, ↓reduceIte, hrow]
  rw [LawfulIntegralDomain.sub_eq_zero_iff]
  exact Dsig.Spine.IntMulExponent.mul_in_exponent_exact bin320.generator_hasOrder
    (u64_mul_lt_order320 _ _) (u64_lohi_lt_order320 _ _)

/-- If any multiplication row of `c` fails on `w`, then `mulDefectTab` is nonzero at some
index `< 2 ^ mulVars`. -/
theorem exists_mulDefect_nonzero_of_not_mulSat (c : SlabCircuit) (w : Nat → BitVec 64)
    (mulVars : Nat) (hMuls : c.mulRows.length ≤ 2 ^ mulVars)
    (hbad : ¬ ∀ r ∈ c.mulRows, r.Sat w) :
    ∃ idx, idx < 2 ^ mulVars ∧ mulDefectTab c w idx ≠ zero := by
  have hex : ∃ r, ∃ hr : r < c.mulRows.length, ¬ (c.mulRows[r]'hr).Sat w := by
    refine Classical.byContradiction fun hno => hbad fun row hmem => ?_
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hmem
    exact Classical.byContradiction fun hns => hno ⟨r, hr, hns⟩
  obtain ⟨r, hr, hns⟩ := hex
  exact ⟨r, Nat.lt_of_lt_of_le hr hMuls, fun hz => hns ((mulDefectTab_zero_iff c w r hr).mp hz)⟩

/-- The `GF(2^320)` multiplication zero-check sumcheck summand `eqVec τ · mulDefectTab`. -/
def mulSumcheckTerms (c : SlabCircuit) (w : Nat → BitVec 64) (τ : List E) : List (Term E) :=
  [(one, [Factor.full (eqVec τ), Factor.full (mulDefectTab c w)])]

theorem mulSumcheckTerms_valid (c : SlabCircuit) (w : Nat → BitVec 64) (τ : List E) :
    TermsValid (mulSumcheckTerms c w τ) := by
  intro t ht f hf
  simp only [mulSumcheckTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> exact Factor.full_valid _

theorem mulSumcheckTerms_deg_le_2 (c : SlabCircuit) (w : Nat → BitVec 64) (τ : List E) :
    ∀ t ∈ mulSumcheckTerms c w τ, ∀ i, termDeg t i ≤ 2 := by
  intro t ht i
  simp only [mulSumcheckTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht; simp [termDeg, Factor.full]

theorem cubeSum_mulSumcheckTerms_eq_mle (c : SlabCircuit) (w : Nat → BitVec 64) (τ : List E) :
    cubeSum (mulSumcheckTerms c w τ) τ.length = Dsig.Piop.Twist.mle (mulDefectTab c w) τ := by
  rw [← sum_eq_mul_eq_mle]
  unfold cubeSum
  apply sumTo_congr
  intro x _
  rw [← eqVec_eq_eqTab char2_binExt320 τ x]
  simp only [mulSumcheckTerms, evalTerms, prodAt, Factor.full]
  field_alg

/-- Verifier acceptance of the `GF(2^320)` multiplication zero-check + degree-2 sumcheck at `(τ, ρ)`. -/
def mulSumcheckAccepts (c : SlabCircuit) (w : Nat → BitVec 64)
    (mulP : List E → List E → UniPoly E) (τ ρ : List E) : Bool :=
  decide (scRun (mulP τ) (fun _ => 2) [] zero ρ = some (evalMle (mulSumcheckTerms c w τ) ρ))

/-- **Soundness of the `GF(2^320)` multiplication zero-check + sumcheck (`mulRow_zerocheck_sumcheck_sound`):**
if ANY multiplication row of `c` fails on `w`, then across `(τ, ρ) ∈ E^mulVars × E^mulVars` the
degree-2 sumcheck accepts on at most a `3 · mulVars / 2^320` fraction. -/
theorem mulRow_zerocheck_sumcheck_sound (c : SlabCircuit) (w : Nat → BitVec 64)
    (mulVars : Nat) (hMuls : c.mulRows.length ≤ 2 ^ mulVars)
    (hbad : ¬ ∀ r ∈ c.mulRows, r.Sat w)
    (mulP : List E → List E → UniPoly E) :
    let S := BinExt320.elems
    let ST := tuples S mulVars
    ((coinPairs ST ST).filter fun p => mulSumcheckAccepts c w mulP p.1 p.2).length * 2 ^ 320 ≤
      (3 * mulVars) * (coinPairs ST ST).length := by
  intro S ST
  have hSlen : S.length = 2 ^ 320 := BinExt320.length_elems
  have hSTlen : ST.length = S.length ^ mulVars := length_tuples_eq S mulVars
  have hne := exists_mulDefect_nonzero_of_not_mulSat c w mulVars hMuls hbad
  have hzero := mle_zero_count S BinExt320.nodup_elems (mulDefectTab c w) mulVars hne
  let badTau : List E → Bool := fun τ => decide (Dsig.Piop.Twist.mle (mulDefectTab c w) τ = zero)
  have hTwo := two_stage_weighted_le ST ST badTau
    (fun p => mulSumcheckAccepts c w mulP p.1 p.2)
    ((ST.filter badTau).length) (2 * mulVars) S.length (Nat.le_refl _) (fun τ hτ hgood => by
      have hτlen : τ.length = mulVars := mem_tuples_length S mulVars τ hτ
      have hnz : zero ≠ cubeSum (mulSumcheckTerms c w τ) mulVars := by
        rw [← hτlen, cubeSum_mulSumcheckTerms_eq_mle]
        intro heq
        have htr : badTau τ = true := decide_eq_true heq.symm
        rw [hgood] at htr
        exact absurd htr (by decide)
      have hsc := sumcheck_sound_terms S BinExt320.nodup_elems mulVars (mulSumcheckTerms c w τ)
        (mulSumcheckTerms_valid c w τ) (fun _ => 2) (mulSumcheckTerms_deg_le_2 c w τ)
        (mulP τ) zero hnz
      rw [degSum_const _ 2 mulVars 0 (fun _ _ => rfl), Nat.mul_comm mulVars 2, ← hSTlen] at hsc
      exact hsc)
  rw [length_coinPairs, ← hSlen]
  have h1 : (ST.filter badTau).length * S.length ≤ mulVars * ST.length := by
    rw [hSTlen]; exact hzero
  calc ((coinPairs ST ST).filter fun p => mulSumcheckAccepts c w mulP p.1 p.2).length * S.length
      ≤ ((ST.filter badTau).length * S.length + ST.length * (2 * mulVars)) * ST.length := hTwo
    _ ≤ (mulVars * ST.length + ST.length * (2 * mulVars)) * ST.length :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right h1 _)
    _ = (3 * mulVars) * (ST.length * ST.length) := by
        rw [Nat.mul_comm ST.length (2 * mulVars), ← Nat.add_mul,
          show mulVars + 2 * mulVars = 3 * mulVars by omega, Nat.mul_assoc]

/-! ### `allShoutReads` (`Twist` lookup) zero-check + degree-2 sumcheck over `GF(2^320)` -/

/-- Number of scalar defect entries emitted for a single `ShoutReadRow`. -/
def shoutReadCheckCount (rd : ShoutReadRow) : Nat :=
  1 + 64 * rd.vals.length

/-- Total scalar lookup defect entries for all reads of `c` (depends only on `c`, never on `w`). -/
def shoutCheckCount (c : SlabCircuit) : Nat :=
  (c.allShoutReads.map shoutReadCheckCount).sum

/-- Bit-level `GF(2^320)` defect vector for one `ShoutReadRow`: emits `zero` everywhere iff
`rd.Sat tables w`, and emits `one` on any invalid table ID, arity mismatch, or out-of-range
address (never reading out-of-bounds witness entries). -/
def shoutReadDefectList (tables : List ShoutTableDecl) (w : Nat → BitVec 64)
    (rd : ShoutReadRow) : List E :=
  match tables[rd.tableId]? with
  | some decl =>
    if rd.vals.length = decl.tupleWords then
      if (rd.addr.eval w).toNat < 2 ^ decl.addrBits then
        zero ::
          ((List.range rd.vals.length).flatMap fun j =>
            (List.range 64).map fun b =>
              sub (bit (((rd.vals.getD j SlabLin.zero).eval w).getLsbD b))
                (bit ((decl.entryWord w (rd.addr.eval w).toNat j).getLsbD b)))
      else
        List.replicate (shoutReadCheckCount rd) one
    else
      List.replicate (shoutReadCheckCount rd) one
  | none =>
    List.replicate (shoutReadCheckCount rd) one

private theorem flatMap_range64_length (n : Nat) (f : Nat → Nat → E) :
    ((List.range n).flatMap fun j => (List.range 64).map (f j)).length = 64 * n := by
  have hgo : ∀ (l : List Nat),
      (l.flatMap fun j => (List.range 64).map (f j)).length = 64 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
        List.length_cons, Nat.mul_succ]
      omega
  rw [hgo, List.length_range]

theorem shoutReadDefectList_length (tables : List ShoutTableDecl) (w : Nat → BitVec 64)
    (rd : ShoutReadRow) :
    (shoutReadDefectList tables w rd).length = shoutReadCheckCount rd := by
  unfold shoutReadDefectList
  cases tables[rd.tableId]? with
  | none => exact List.length_replicate
  | some decl =>
    dsimp only
    split
    · split
      · simp only [List.length_cons, flatMap_range64_length, shoutReadCheckCount]
        omega
      · exact List.length_replicate
    · exact List.length_replicate

/-- Concatenated `GF(2^320)` lookup defect vector across all reads of `c`. -/
def shoutDefectList (c : SlabCircuit) (w : Nat → BitVec 64) : List E :=
  c.allShoutReads.flatMap (shoutReadDefectList c.shoutTables w)

theorem shoutDefectList_length (c : SlabCircuit) (w : Nat → BitVec 64) :
    (shoutDefectList c w).length = shoutCheckCount c := by
  unfold shoutDefectList shoutCheckCount
  have hgo : ∀ (l : List ShoutReadRow),
      (l.flatMap (shoutReadDefectList c.shoutTables w)).length =
        (l.map shoutReadCheckCount).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, shoutReadDefectList_length, ih,
        List.map_cons, List.sum_cons]
  exact hgo c.allShoutReads

/-- Indexed `GF(2^320)` lookup defect table of `c` on `w`. -/
def shoutDefectTab (c : SlabCircuit) (w : Nat → BitVec 64) (idx : Nat) : E :=
  (shoutDefectList c w).getD idx zero

/-- Exact equivalence: `shoutReadDefectList` vanishes iff `rd.Sat tables w`. -/
theorem shoutReadDefectList_zero_iff (tables : List ShoutTableDecl) (w : Nat → BitVec 64)
    (rd : ShoutReadRow) :
    (∀ x ∈ shoutReadDefectList tables w rd, x = zero) ↔ rd.Sat tables w := by
  have honeMem : one ∈ List.replicate (shoutReadCheckCount rd) (one : E) := by
    rw [List.mem_replicate]
    exact ⟨by unfold shoutReadCheckCount; omega, rfl⟩
  constructor
  · intro hall
    unfold shoutReadDefectList at hall
    cases htab : tables[rd.tableId]? with
    | none =>
      rw [htab] at hall
      exact absurd (hall one honeMem).symm LawfulIntegralDomain.zero_ne_one
    | some decl =>
      rw [htab] at hall
      dsimp only at hall
      by_cases hlen : rd.vals.length = decl.tupleWords
      · rw [ite_eq_left hlen] at hall
        by_cases haddr : (rd.addr.eval w).toNat < 2 ^ decl.addrBits
        · rw [ite_eq_left haddr] at hall
          refine ⟨decl, htab, hlen, haddr, fun j hj => ?_⟩
          apply BitVec.eq_of_getLsbD_eq
          intro b hb
          have hget : rd.vals.getD j SlabLin.zero = rd.vals[j]'hj := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          have hmem : (sub (bit (((rd.vals.getD j SlabLin.zero).eval w).getLsbD b))
              (bit ((decl.entryWord w (rd.addr.eval w).toNat j).getLsbD b)) : E) ∈
              (zero : E) :: ((List.range rd.vals.length).flatMap fun j' =>
                (List.range 64).map fun b' =>
                  (sub (bit (((rd.vals.getD j' SlabLin.zero).eval w).getLsbD b'))
                    (bit ((decl.entryWord w (rd.addr.eval w).toNat j').getLsbD b')) : E)) :=
            List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
              List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩⟩)
          have hz := hall _ hmem
          rw [hget] at hz
          exact bit_inj (eq_of_sub_eq_zero hz)
        · rw [ite_eq_right haddr] at hall
          exact absurd (hall one honeMem).symm LawfulIntegralDomain.zero_ne_one
      · rw [ite_eq_right hlen] at hall
        exact absurd (hall one honeMem).symm LawfulIntegralDomain.zero_ne_one
  · rintro ⟨decl, htab, hlen, haddr, hvals⟩ x hx
    unfold shoutReadDefectList at hx
    rw [htab] at hx
    dsimp only at hx
    rw [ite_eq_left hlen, ite_eq_left haddr] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · rfl
    · obtain ⟨j, hj, hx''⟩ := List.mem_flatMap.mp hx'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx''
      have hj' : j < rd.vals.length := List.mem_range.mp hj
      have hget : rd.vals.getD j SlabLin.zero = rd.vals[j]'hj' := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
      rw [hget, hvals j hj', sub_eq_add_binExt, Dsig.Spine.BinPcsVerify.add_self]

/-- If any lookup read of `c` fails on `w`, then `shoutDefectTab` is nonzero at some
index `< 2 ^ shoutVars`. -/
theorem exists_shoutDefect_nonzero_of_not_shoutSat (c : SlabCircuit) (w : Nat → BitVec 64)
    (shoutVars : Nat) (hShouts : shoutCheckCount c ≤ 2 ^ shoutVars)
    (hbad : ¬ ∀ rd ∈ c.allShoutReads, rd.Sat c.shoutTables w) :
    ∃ idx, idx < 2 ^ shoutVars ∧ shoutDefectTab c w idx ≠ zero := by
  have hex : ∃ rd ∈ c.allShoutReads, ¬ rd.Sat c.shoutTables w :=
    Classical.byContradiction fun hno => hbad fun rd hrd =>
      Classical.byContradiction fun hns => hno ⟨rd, hrd, hns⟩
  obtain ⟨rd, hrd, hns⟩ := hex
  have hx : ∃ x ∈ shoutReadDefectList c.shoutTables w rd, x ≠ zero :=
    Classical.byContradiction fun hno => hns ((shoutReadDefectList_zero_iff c.shoutTables w rd).mp
      fun x hx => Classical.byContradiction fun hne => hno ⟨x, hx, hne⟩)
  obtain ⟨x, hx, hne⟩ := hx
  have hmem : x ∈ shoutDefectList c w := List.mem_flatMap.mpr ⟨rd, hrd, hx⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
  have hget : shoutDefectTab c w idx = (shoutDefectList c w)[idx]'hidx := by
    unfold shoutDefectTab
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  refine ⟨idx, ?_, by rw [hget]; exact hne⟩
  rw [shoutDefectList_length] at hidx
  exact Nat.lt_of_lt_of_le hidx hShouts

/-- The `GF(2^320)` lookup zero-check sumcheck summand `eqVec τ · shoutDefectTab`. -/
def shoutSumcheckTerms (c : SlabCircuit) (w : Nat → BitVec 64) (τ : List E) : List (Term E) :=
  [(one, [Factor.full (eqVec τ), Factor.full (shoutDefectTab c w)])]

theorem shoutSumcheckTerms_valid (c : SlabCircuit) (w : Nat → BitVec 64) (τ : List E) :
    TermsValid (shoutSumcheckTerms c w τ) := by
  intro t ht f hf
  simp only [shoutSumcheckTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> exact Factor.full_valid _

theorem shoutSumcheckTerms_deg_le_2 (c : SlabCircuit) (w : Nat → BitVec 64) (τ : List E) :
    ∀ t ∈ shoutSumcheckTerms c w τ, ∀ i, termDeg t i ≤ 2 := by
  intro t ht i
  simp only [shoutSumcheckTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht; simp [termDeg, Factor.full]

theorem cubeSum_shoutSumcheckTerms_eq_mle (c : SlabCircuit) (w : Nat → BitVec 64) (τ : List E) :
    cubeSum (shoutSumcheckTerms c w τ) τ.length = Dsig.Piop.Twist.mle (shoutDefectTab c w) τ := by
  rw [← sum_eq_mul_eq_mle]
  unfold cubeSum
  apply sumTo_congr
  intro x _
  rw [← eqVec_eq_eqTab char2_binExt320 τ x]
  simp only [shoutSumcheckTerms, evalTerms, prodAt, Factor.full]
  field_alg

/-- Verifier acceptance of the `GF(2^320)` lookup zero-check + degree-2 sumcheck at `(τ, ρ)`. -/
def shoutSumcheckAccepts (c : SlabCircuit) (w : Nat → BitVec 64)
    (shoutP : List E → List E → UniPoly E) (τ ρ : List E) : Bool :=
  decide (scRun (shoutP τ) (fun _ => 2) [] zero ρ = some (evalMle (shoutSumcheckTerms c w τ) ρ))

/-- **Soundness of the `GF(2^320)` lookup zero-check + sumcheck (`shoutRead_zerocheck_sumcheck_sound`):**
if ANY lookup read of `c` fails on `w`, then across `(τ, ρ) ∈ E^shoutVars × E^shoutVars` the
degree-2 sumcheck accepts on at most a `3 · shoutVars / 2^320` fraction. -/
theorem shoutRead_zerocheck_sumcheck_sound (c : SlabCircuit) (w : Nat → BitVec 64)
    (shoutVars : Nat) (hShouts : shoutCheckCount c ≤ 2 ^ shoutVars)
    (hbad : ¬ ∀ rd ∈ c.allShoutReads, rd.Sat c.shoutTables w)
    (shoutP : List E → List E → UniPoly E) :
    let S := BinExt320.elems
    let ST := tuples S shoutVars
    ((coinPairs ST ST).filter fun p => shoutSumcheckAccepts c w shoutP p.1 p.2).length * 2 ^ 320 ≤
      (3 * shoutVars) * (coinPairs ST ST).length := by
  intro S ST
  have hSlen : S.length = 2 ^ 320 := BinExt320.length_elems
  have hSTlen : ST.length = S.length ^ shoutVars := length_tuples_eq S shoutVars
  have hne := exists_shoutDefect_nonzero_of_not_shoutSat c w shoutVars hShouts hbad
  have hzero := mle_zero_count S BinExt320.nodup_elems (shoutDefectTab c w) shoutVars hne
  let badTau : List E → Bool := fun τ => decide (Dsig.Piop.Twist.mle (shoutDefectTab c w) τ = zero)
  have hTwo := two_stage_weighted_le ST ST badTau
    (fun p => shoutSumcheckAccepts c w shoutP p.1 p.2)
    ((ST.filter badTau).length) (2 * shoutVars) S.length (Nat.le_refl _) (fun τ hτ hgood => by
      have hτlen : τ.length = shoutVars := mem_tuples_length S shoutVars τ hτ
      have hnz : zero ≠ cubeSum (shoutSumcheckTerms c w τ) shoutVars := by
        rw [← hτlen, cubeSum_shoutSumcheckTerms_eq_mle]
        intro heq
        have htr : badTau τ = true := decide_eq_true heq.symm
        rw [hgood] at htr
        exact absurd htr (by decide)
      have hsc := sumcheck_sound_terms S BinExt320.nodup_elems shoutVars (shoutSumcheckTerms c w τ)
        (shoutSumcheckTerms_valid c w τ) (fun _ => 2) (shoutSumcheckTerms_deg_le_2 c w τ)
        (shoutP τ) zero hnz
      rw [degSum_const _ 2 shoutVars 0 (fun _ _ => rfl), Nat.mul_comm shoutVars 2, ← hSTlen] at hsc
      exact hsc)
  rw [length_coinPairs, ← hSlen]
  have h1 : (ST.filter badTau).length * S.length ≤ shoutVars * ST.length := by
    rw [hSTlen]; exact hzero
  calc ((coinPairs ST ST).filter fun p => shoutSumcheckAccepts c w shoutP p.1 p.2).length * S.length
      ≤ ((ST.filter badTau).length * S.length + ST.length * (2 * shoutVars)) * ST.length := hTwo
    _ ≤ (shoutVars * ST.length + ST.length * (2 * shoutVars)) * ST.length :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right h1 _)
    _ = (3 * shoutVars) * (ST.length * ST.length) := by
        rw [Nat.mul_comm ST.length (2 * shoutVars), ← Nat.add_mul,
          show shoutVars + 2 * shoutVars = 3 * shoutVars by omega, Nat.mul_assoc]

/-! ## 3. Composed `ZKU1` `UniformPlan` Verifier → `∃ w, SlabCircuit.Sat c pubIo w` Bridge -/

/-- Exact `ZKU1` `UniformPlan` statement-and-opening soundness bound:
`2^-openingBits` (`verify_opening_sound` under `[CWYZ26]` + grinding) plus the `GF(2^320)`
`pubIoWords` Schwartz–Zippel, AND-row degree-3 sumcheck, `IntMul` degree-2 sumcheck, and
`SelfShout` lookup degree-2 sumcheck bounds across `l` close stage-0 tables. -/
def zku1SoundnessBound (r : Row) (l pubIoLen rowVars mulVars shoutVars : Nat) : Frac :=
  Frac.twoNeg r.openingBits +
    ⟨l * (pubIoLen * 64 + 4 * (rowVars + 6) + 3 * mulVars + 3 * shoutVars), 2 ^ 320,
      Nat.two_pow_pos 320⟩

/-- Statement-level coins `(γ, ((τ_and, ρ_and), ((τ_mul, ρ_mul), (τ_shout, ρ_shout))))` drawn
after committing to the stage-0 `UniformPlan` root. -/
abbrev Zku1StmtCoin := E × ((List E × List E) × ((List E × List E) × (List E × List E)))

/-- Opening-level coins `(powWord, ((η, α), (rs, qIdx)))` of `BinPcsVerify.verify_opening_sound`. -/
abbrev Zku1OpenCoin := Nat × ((E × E) × (List (E × E) × List Nat))

/-- Joint finite coin space `AllStmt × AllOpen` for the composed `ZKU1` verifier. -/
noncomputable def zku1CoinSpace (r : Row) (N rowVars mulVars shoutVars : Nat) :
    List (Zku1StmtCoin × Zku1OpenCoin) :=
  let S := BinExt320.elems
  let ST_and := tuples S (rowVars + 6)
  let ST_mul := tuples S mulVars
  let ST_shout := tuples S shoutVars
  let AllStmt := coinPairs S (coinPairs (coinPairs ST_and ST_and)
    (coinPairs (coinPairs ST_mul ST_mul) (coinPairs ST_shout ST_shout)))
  let AllOpen := coinPairs (List.range (N * 2 ^ r.powBits))
    (coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) r.shape.wordVars)
        (words r.shape.numFibers r.shape.queries)))
  coinPairs AllStmt AllOpen

/-- One authenticated query relation. When comparing many permutations, the
same relation must cover all the reads in the comparison. -/
abbrev QueryRelation := E → E → List (E × E) → List E → List Nat → Bool

/-- The `BinPcs` PoW + opening predicate at row `r`, including the optional folded bank claim. -/
def powWithQuery (r : Row) (query : QueryRelation) (claims : List (Claim E)) (pf : Proof)
    (wc : Option (WordClaimOn E)) (wEval : E → E → List E → E)
    (cOpen : Zku1OpenCoin) : Bool :=
  (cOpen.1 % 2 ^ r.powBits == 0) &&
    binPcsVerifyAt bin320 r.shape claims wc (laneEvalsOf pf) (ringPOf r claims (wc.map Prod.snd) pf) (finalOf pf)
      (finalEvalOf r.finalVars) wEval query
      cOpen.2.1.1 cOpen.2.1.2 cOpen.2.2.1 cOpen.2.2.2

/-- A fixed permutation authenticates the reads by checking the Merkle paths. -/
def binPcsPowAcceptsWords [Permutation] (r : Row) (root : Bytes) (claims : List (Claim E)) (pf : Proof)
    (wc : Option (WordClaimOn E)) (wEval : E → E → List E → E)
    (cOpen : Zku1OpenCoin) : Bool :=
  powWithQuery r (baseFoldOf (.turboShake r.target.digestBytes) r root pf) claims pf wc wEval cOpen

/-- Specialization without a bank claim. -/
def binPcsPowAccepts [Permutation] (r : Row) (root : Bytes) (claims : List (Claim E)) (pf : Proof) :
    Zku1OpenCoin → Bool :=
  binPcsPowAcceptsWords r root claims pf none (wEvalOf claims)

/-- The composed `ZKU1` verifier predicate at adaptive statement coins
`cStmt = (γ, ((τ_and, ρ_and), ((τ_mul, ρ_mul), (τ_shout, ρ_shout))))` and opening coins `cOpen`:
checks the `pubIoWords` polynomial identity, the `GF(2^320)` AND-row degree-3 sumcheck, the
`GF(2^320)` `IntMul` degree-2 sumcheck, the `GF(2^320)` `SelfShout` lookup degree-2 sumcheck,
AND the `UniformPlan` `BinPcs` PoW + opening (`binPcsPowAcceptsWords`). -/
def verifyWithQuery (u : UniformPlanSpec) (query : Zku1StmtCoin → QueryRelation)
    (claimsOf : Zku1StmtCoin → List (Claim E))
    (pfOf : Zku1StmtCoin → Proof)
    (andP mulP shoutP : List E → List E → UniPoly E)
    (pubIoEval : E → E)
    (andTermEval mulTermEval shoutTermEval : List E → List E → E)
    (wcOf : Zku1StmtCoin → Option (WordClaimOn E))
    (wEval : Zku1StmtCoin → E → E → List E → E)
    (c : Zku1StmtCoin × Zku1OpenCoin) : Bool :=
  decide (pubIoEval c.1.1 = zero) &&
    decide (scRun (andP c.1.2.1.1) (fun _ => 3) [] zero c.1.2.1.2 =
      some (andTermEval c.1.2.1.1 c.1.2.1.2)) &&
    decide (scRun (mulP c.1.2.2.1.1) (fun _ => 2) [] zero c.1.2.2.1.2 =
      some (mulTermEval c.1.2.2.1.1 c.1.2.2.1.2)) &&
    decide (scRun (shoutP c.1.2.2.2.1) (fun _ => 2) [] zero c.1.2.2.2.2 =
      some (shoutTermEval c.1.2.2.2.1 c.1.2.2.2.2)) &&
    powWithQuery u.row (query c.1) (claimsOf c.1) (pfOf c.1) (wcOf c.1) (wEval c.1) c.2

/-- The interactive comparison for a fixed commitment and permutation. -/
def zku1VerifyAtWords [Permutation] (u : UniformPlanSpec) (root : Bytes)
    (claimsOf : Zku1StmtCoin → List (Claim E))
    (pfOf : Zku1StmtCoin → Proof)
    (andP mulP shoutP : List E → List E → UniPoly E)
    (pubIoEval : E → E)
    (andTermEval mulTermEval shoutTermEval : List E → List E → E)
    (wcOf : Zku1StmtCoin → Option (WordClaimOn E))
    (wEval : Zku1StmtCoin → E → E → List E → E)
    (c : Zku1StmtCoin × Zku1OpenCoin) : Bool :=
  verifyWithQuery u (fun cs => baseFoldOf (.turboShake u.row.target.digestBytes) u.row root (pfOf cs))
    claimsOf pfOf andP mulP shoutP pubIoEval andTermEval mulTermEval shoutTermEval wcOf wEval c

/-- Specialization to ordinary bit claims. -/
def zku1VerifyAt [Permutation] (u : UniformPlanSpec) (root : Bytes)
    (claimsOf : Zku1StmtCoin → List (Claim E))
    (pfOf : Zku1StmtCoin → Proof)
    (andP mulP shoutP : List E → List E → UniPoly E)
    (pubIoEval : E → E)
    (andTermEval mulTermEval shoutTermEval : List E → List E → E) :
    Zku1StmtCoin × Zku1OpenCoin → Bool :=
  zku1VerifyAtWords u root claimsOf pfOf andP mulP shoutP pubIoEval
    andTermEval mulTermEval shoutTermEval (fun _ => none) (fun cs => wEvalOf (claimsOf cs))

/-- **Claim-to-table binding contract for `ZKU1` (`Zku1ClaimBinding`):**
whenever all opening claims `claimsOf cStmt` hold on a committed stage-0 table `codeTable`, the
extracted unmasked witness `w := extractUniformWitness u P codeTable` agrees with the verifier's
four terminal evaluation claims (`pubIo`, AND-row sumcheck, `IntMul` sumcheck, and `SelfShout`
sumcheck). Established in general by `zku1ClaimBinding_of_witnessBitClaims`. -/
def Zku1ClaimBinding (u : UniformPlanSpec) (c : SlabCircuit) (P : SlabPlan)
    (pubIo : List (BitVec 64))
    (claimsOf : Zku1StmtCoin → List (Claim E))
    (pubIoEval : E → E)
    (andTermEval mulTermEval shoutTermEval : List E → List E → E) : Prop :=
  ∀ (cStmt : Zku1StmtCoin) (codeTable : Nat → GF2_64),
    (∀ cl ∈ claimsOf cStmt, cl.Holds (committedBitTable codeTable)) →
      let w := extractUniformWitness u P codeTable
      pubIoEval cStmt.1 = pubIoPoly c pubIo w cStmt.1 ∧
      andTermEval cStmt.2.1.1 cStmt.2.1.2 = evalMle (andSumcheckTerms c w cStmt.2.1.1) cStmt.2.1.2 ∧
      mulTermEval cStmt.2.2.1.1 cStmt.2.2.1.2 =
        evalMle (mulSumcheckTerms c w cStmt.2.2.1.1) cStmt.2.2.1.2 ∧
      shoutTermEval cStmt.2.2.2.1 cStmt.2.2.2.2 =
        evalMle (shoutSumcheckTerms c w cStmt.2.2.2.1) cStmt.2.2.2.2

/-- Terminal binding suffices on the list members satisfying both kinds of opening. -/
def Zku1MemberBinding (u : UniformPlanSpec) (c : SlabCircuit) (P : SlabPlan)
    (pubIo : List (BitVec 64))
    (claimsOf : Zku1StmtCoin → List (Claim E))
    (pubIoEval : E → E)
    (andTermEval mulTermEval shoutTermEval : List E → List E → E)
    (wcOf : Zku1StmtCoin → Option (WordClaimOn E))
    (members : List (BinPcsMember bin320)) : Prop :=
  ∀ (cStmt : Zku1StmtCoin), ∀ m ∈ members,
    (∀ cl ∈ claimsOf cStmt, cl.Holds (committedBitTable m.wTable)) →
    (∀ wc ∈ wcOf cStmt, wc.2 = wordTrue m.wTable wc.1) →
      let w := extractUniformWitness u P m.wTable
      pubIoEval cStmt.1 = pubIoPoly c pubIo w cStmt.1 ∧
      andTermEval cStmt.2.1.1 cStmt.2.1.2 = evalMle (andSumcheckTerms c w cStmt.2.1.1) cStmt.2.1.2 ∧
      mulTermEval cStmt.2.2.1.1 cStmt.2.2.1.2 =
        evalMle (mulSumcheckTerms c w cStmt.2.2.1.1) cStmt.2.2.1.2 ∧
      shoutTermEval cStmt.2.2.2.1 cStmt.2.2.2.2 =
        evalMle (shoutSumcheckTerms c w cStmt.2.2.2.1) cStmt.2.2.2.2

/-- Bit position in the committed stage-0 code-order table corresponding to bit `b` of witness word `i`. -/
def witnessBitPos (u : UniformPlanSpec) (P : SlabPlan) (i b : Nat) : Nat :=
  64 * u.codeIndex (P.wordPos i b / 64) + P.wordPos i b % 64

/-- Complete list of committed-table bit claims pinning witness words `0 ..< numWords` to `codeTable₀`. -/
def witnessBitClaims (u : UniformPlanSpec) (P : SlabPlan) (numWords : Nat)
    (codeTable₀ : Nat → GF2_64) : List (Claim E) :=
  (List.range numWords).flatMap fun i =>
    (List.range 64).map fun b =>
      bitClaim (6 + u.row.shape.wordVars) (witnessBitPos u P i b)
        (tableBit (tableOfCodeOrder u codeTable₀) (P.wordPos i b))

private theorem list_flatMap_congr {α β : Type} {f g : α → List β} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, list_flatMap_congr l fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem slabLin_eval_congr {n : Nat} {lin : SlabLin} (hb : lin.Bounded n)
    {w₁ w₂ : Nat → BitVec 64} (heq : ∀ i < n, w₁ i = w₂ i) :
    lin.eval w₁ = lin.eval w₂ := by
  unfold SlabLin.eval
  have hgo : ∀ (ts : List (Nat × SlabShiftOp)) (acc : BitVec 64),
      (∀ t ∈ ts, t.1 < n) →
      ts.foldl (fun a t => a ^^^ t.2.eval (w₁ t.1)) acc =
        ts.foldl (fun a t => a ^^^ t.2.eval (w₂ t.1)) acc := by
    intro ts
    induction ts with
    | nil => intros; rfl
    | cons t ts ih =>
      intro acc hts
      simp only [List.foldl_cons]
      rw [heq t.1 (hts t List.mem_cons_self)]
      exact ih _ fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')
  exact hgo lin.terms lin.constWord hb

private theorem tableBit_witnessBitPos (u : UniformPlanSpec) (P : SlabPlan)
    (codeTable : Nat → GF2_64) (i b : Nat) :
    tableBit codeTable (witnessBitPos u P i b) =
      tableBit (tableOfCodeOrder u codeTable) (P.wordPos i b) := by
  unfold tableBit witnessBitPos tableOfCodeOrder
  have hlt : P.wordPos i b % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv : (64 * u.codeIndex (P.wordPos i b / 64) + P.wordPos i b % 64) / 64 =
      u.codeIndex (P.wordPos i b / 64) := by omega
  have hmod : (64 * u.codeIndex (P.wordPos i b / 64) + P.wordPos i b % 64) % 64 =
      P.wordPos i b % 64 := by omega
  rw [hdiv, hmod]

/-- **General proof of `Zku1ClaimBinding` from witness bit claims (`zku1ClaimBinding_of_witnessBitClaims`):**
whenever `claimsOf cStmt` includes `witnessBitClaims u P c.numWords codeTable₀` for a well-formed
circuit `c` whose witness words lie in `2 ^ u.row.shape.wordVars`, every table meeting those claims
extracts the same witness `w₀` on `< c.numWords`, so all four terminal polynomial/MLE evaluations
are identically bound to `w₀`. -/
theorem zku1ClaimBinding_of_witnessBitClaims (u : UniformPlanSpec)
    (hf0 : u.f0 ≤ u.row.shape.wordVars)
    (c : SlabCircuit) (hwf : c.WF) (P : SlabPlan)
    (hPos : ∀ i < c.numWords, ∀ b < 64, P.wordPos i b / 64 < 2 ^ u.row.shape.wordVars)
    (pubIo : List (BitVec 64)) (hPubLen : pubIo.length = c.pubIoWords.length)
    (codeTable₀ : Nat → GF2_64)
    (claimsOf : Zku1StmtCoin → List (Claim E))
    (hSub : ∀ cStmt cl, cl ∈ witnessBitClaims u P c.numWords codeTable₀ → cl ∈ claimsOf cStmt) :
    let w₀ := extractUniformWitness u P codeTable₀
    Zku1ClaimBinding u c P pubIo claimsOf
      (pubIoPoly c pubIo w₀)
      (fun τ ρ => evalMle (andSumcheckTerms c w₀ τ) ρ)
      (fun τ ρ => evalMle (mulSumcheckTerms c w₀ τ) ρ)
      (fun τ ρ => evalMle (shoutSumcheckTerms c w₀ τ) ρ) := by
  intro w₀ cStmt codeTable hcl
  let w := extractUniformWitness u P codeTable
  have hwEq : ∀ i < c.numWords, w₀ i = w i := by
    intro i hi
    unfold w₀ w extractUniformWitness slabTrace
    congr 1
    apply natOfBits_congr 64
    intro b hb
    have hmem : bitClaim (6 + u.row.shape.wordVars) (witnessBitPos u P i b)
        (tableBit (tableOfCodeOrder u codeTable₀) (P.wordPos i b)) ∈
        witnessBitClaims u P c.numWords codeTable₀ :=
      List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩⟩
    have hHolds := hcl _ (hSub cStmt _ hmem)
    have hci : u.codeIndex (P.wordPos i b / 64) < 2 ^ u.row.shape.wordVars :=
      u.codeIndex_lt hf0 _ (hPos i hi b hb)
    have hposLt : witnessBitPos u P i b < 2 ^ (6 + u.row.shape.wordVars) := by
      unfold witnessBitPos
      rw [Nat.pow_add]
      have h64 : (2 : Nat) ^ 6 = 64 := by decide
      have hmod : P.wordPos i b % 64 < 64 := Nat.mod_lt _ (by decide)
      have hmul : (u.codeIndex (P.wordPos i b / 64) + 1) * 64 ≤ 2 ^ u.row.shape.wordVars * 64 :=
        Nat.mul_le_mul_right 64 hci
      rw [h64, Nat.mul_comm 64]
      omega
    have hbit := (bitClaim_holds_iff codeTable (6 + u.row.shape.wordVars)
      (witnessBitPos u P i b) _ (by omega) hposLt).mp hHolds
    rw [tableBit_witnessBitPos] at hbit
    exact hbit.symm
  have hPub : pubIoPoly c pubIo w₀ cStmt.1 = pubIoPoly c pubIo w cStmt.1 := by
    unfold pubIoPoly pubIoDefectList
    congr 1
    refine list_flatMap_congr _ fun k hk => List.map_congr_left fun j _ => ?_
    have hk' : k < c.pubIoWords.length := by rw [← hPubLen]; exact List.mem_range.mp hk
    have hget : c.pubIoWords.getD k 0 = c.pubIoWords[k]'hk' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    rw [hget, hwEq _ (hwf.1 _ (List.getElem_mem hk'))]
  have hAnd : andSumcheckTerms c w₀ cStmt.2.1.1 = andSumcheckTerms c w cStmt.2.1.1 := by
    have hA : andATab c w₀ = andATab c w := by
      funext idx; unfold andATab
      by_cases hlt : idx / 64 < c.allAndRows.length
      · simp only [hlt, ↓reduceIte]
        have hrow : andRowAt c (idx / 64) = c.allAndRows[idx / 64]'hlt := by
          unfold andRowAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hrow, slabLin_eval_congr (hwf.2.1 _ (List.getElem_mem hlt)).1 hwEq]
      · simp [hlt]
    have hB : andBTab c w₀ = andBTab c w := by
      funext idx; unfold andBTab
      by_cases hlt : idx / 64 < c.allAndRows.length
      · simp only [hlt, ↓reduceIte]
        have hrow : andRowAt c (idx / 64) = c.allAndRows[idx / 64]'hlt := by
          unfold andRowAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hrow, slabLin_eval_congr (hwf.2.1 _ (List.getElem_mem hlt)).2.1 hwEq]
      · simp [hlt]
    have hC : andCTab c w₀ = andCTab c w := by
      funext idx; unfold andCTab
      by_cases hlt : idx / 64 < c.allAndRows.length
      · simp only [hlt, ↓reduceIte]
        have hrow : andRowAt c (idx / 64) = c.allAndRows[idx / 64]'hlt := by
          unfold andRowAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hrow, slabLin_eval_congr (hwf.2.1 _ (List.getElem_mem hlt)).2.2 hwEq]
      · simp [hlt]
    unfold andSumcheckTerms; rw [hA, hB, hC]
  have hMul : mulSumcheckTerms c w₀ cStmt.2.2.1.1 = mulSumcheckTerms c w cStmt.2.2.1.1 := by
    have hM : mulDefectTab c w₀ = mulDefectTab c w := by
      funext idx; unfold mulDefectTab
      by_cases hlt : idx < c.mulRows.length
      · simp only [hlt, ↓reduceIte]
        have hrow : mulRowAt c idx = c.mulRows[idx]'hlt := by
          unfold mulRowAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        have hb := hwf.2.2.1 _ (List.getElem_mem hlt)
        rw [hrow, slabLin_eval_congr hb.1 hwEq, slabLin_eval_congr hb.2.1 hwEq,
          slabLin_eval_congr hb.2.2.1 hwEq, slabLin_eval_congr hb.2.2.2 hwEq]
      · simp [hlt]
    unfold mulSumcheckTerms; rw [hM]
  have hShout : shoutSumcheckTerms c w₀ cStmt.2.2.2.1 = shoutSumcheckTerms c w cStmt.2.2.2.1 := by
    have hS : shoutDefectTab c w₀ = shoutDefectTab c w := by
      funext idx; unfold shoutDefectTab shoutDefectList
      congr 1
      refine list_flatMap_congr _ fun rd hrd => ?_
      have hrb := hwf.2.2.2.2 rd hrd
      unfold shoutReadDefectList
      cases htab : c.shoutTables[rd.tableId]? with
      | none => rfl
      | some decl =>
        dsimp only
        rw [slabLin_eval_congr hrb.2.1 hwEq]
        by_cases hlen : rd.vals.length = decl.tupleWords
        · simp only [hlen, ↓reduceIte]
          by_cases haddr : (rd.addr.eval w).toNat < 2 ^ decl.addrBits
          · simp only [haddr, ↓reduceIte]
            congr 1
            refine list_flatMap_congr _ fun j hj => List.map_congr_left fun b _ => ?_
            have hjD : j < decl.tupleWords := List.mem_range.mp hj
            have hj' : j < rd.vals.length := by omega
            have hget : rd.vals.getD j SlabLin.zero = rd.vals[j]'hj' := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
            rw [hget, slabLin_eval_congr (hrb.2.2 _ (List.getElem_mem hj')) hwEq]
            have hdwf := hwf.2.2.2.1 decl (List.mem_of_getElem? htab)
            unfold ShoutTableDecl.entryWord
            cases hsrc : decl.source with
            | publicTable rows => rfl
            | witnessSlice off =>
              simp only [ShoutTableDecl.WF, hsrc] at hdwf
              have hmul : ((rd.addr.eval w).toNat + 1) * decl.tupleWords ≤
                  2 ^ decl.addrBits * decl.tupleWords :=
                Nat.mul_le_mul_right decl.tupleWords haddr
              rw [Nat.add_mul, Nat.one_mul] at hmul
              dsimp only
              rw [hwEq _ (by omega)]
          · simp [haddr]
        · simp [hlen]
    unfold shoutSumcheckTerms; rw [hS]
  exact ⟨hPub, by dsimp only; rw [hAnd], by dsimp only; rw [hMul], by dsimp only; rw [hShout]⟩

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

private theorem zku1_term_lift (A K Outer Inner Q R Total : Nat)
    (hsub : A ≤ Outer * K) (hsc : K * Q ≤ R * Inner) (hR : R ≤ Total) :
    A * Q ≤ Total * (Outer * Inner) := by
  calc A * Q
      ≤ (Outer * K) * Q := Nat.mul_le_mul_right Q hsub
    _ = Outer * (K * Q) := Nat.mul_assoc Outer K Q
    _ ≤ Outer * (R * Inner) := Nat.mul_le_mul_left Outer hsc
    _ = R * (Outer * Inner) := by ac_rfl
    _ ≤ Total * (Outer * Inner) := Nat.mul_le_mul_right _ hR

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

variable [Permutation]

variable (u : UniformPlanSpec) (hValid : u.Valid)
  (c : SlabCircuit) (P : SlabPlan) (pubIo : List (BitVec 64))
  (hPubLen : pubIo.length = c.pubIoWords.length)
  (rowVars : Nat) (hRows : c.allAndRows.length ≤ 2 ^ rowVars)
  (mulVars : Nat) (hMuls : c.mulRows.length ≤ 2 ^ mulVars)
  (shoutVars : Nat) (hShouts : shoutCheckCount c ≤ 2 ^ shoutVars)
  (root : Bytes) (N : Nat) (hN : 0 < N)
  (claimsOf : Zku1StmtCoin → List (Claim E))
  (pfOf : Zku1StmtCoin → Proof)
  (andP mulP shoutP : List E → List E → UniPoly E)
  (pubIoEval : E → E)
  (andTermEval mulTermEval shoutTermEval : List E → List E → E)
  (hK : ∀ cStmt, (claimsOf cStmt).length ≤ Row.maxClaims)
  (hclLen : ∀ cStmt, ∀ cl ∈ claimsOf cStmt, cl.1.length = 6 + u.row.shape.wordVars)
  (hBind : Zku1ClaimBinding u c P pubIo claimsOf pubIoEval andTermEval mulTermEval shoutTermEval)
  (traceCollision : Prop) (hnocoll : ¬ traceCollision)
  (members : List (BinPcsMember bin320))
  (hhonest : ∀ cStmt, ∀ m ∈ members,
    m.Honest u.row.shape (claimsOf cStmt) none (finalEvalOf u.row.finalVars) (wEvalOf (claimsOf cStmt)))
  (hbf : ∀ cStmt η α, CWYZ26_AffineBaseFoldSound bin320 u.row.shape
    (baseFoldOf (.turboShake u.row.target.digestBytes) u.row root (pfOf cStmt) η α) (members.map BinPcsMember.trueFinal) traceCollision)

include hValid hPubLen hRows hMuls hShouts hN hclLen hnocoll in
omit [Permutation] in
/-- The joint count for any one query relation at each statement transcript.
The affine bound must hold of this relation, including when it pools reads
from executions under different permutations. Keep the committed tables
and their folds fixed in the outer union bound. Recompute their sum-check
data against the specific batch in the inner count. -/
theorem unsat_with_reweight
    (query : Zku1StmtCoin → QueryRelation)
    (hquery : ∀ cs η α, CWYZ26_AffineBaseFoldSound bin320 u.row.shape
      (query cs η α) (members.map BinPcsMember.trueFinal) traceCollision)
    (wcOf : Zku1StmtCoin → Option (WordClaimOn E))
    (wEval : Zku1StmtCoin → E → E → List E → E)
    (hCapacity : ∀ cs, (claimsOf cs).length + wordCount (wcOf cs) ≤ Row.maxClaims)
    (hBinding : Zku1MemberBinding u c P pubIo claimsOf pubIoEval
      andTermEval mulTermEval shoutTermEval wcOf members)
    (reweight : Zku1StmtCoin → BinPcsMember bin320 → BinPcsMember bin320)
    (hMembers : ∀ cs, ∀ m ∈ members,
      (reweight cs m).wTable = m.wTable ∧ (reweight cs m).trueFinal = m.trueFinal ∧
      (reweight cs m).Honest u.row.shape (claimsOf cs) (wcOf cs) (finalEvalOf u.row.finalVars) (wEval cs))
    (hUnsat : ∀ m ∈ members, ¬ c.Sat pubIo (extractUniformWitness u P m.wTable)) :
    let AllZku1 := zku1CoinSpace u.row N rowVars mulVars shoutVars
    let acc := AllZku1.filter (verifyWithQuery u query claimsOf pfOf andP mulP shoutP pubIoEval
      andTermEval mulTermEval shoutTermEval wcOf wEval)
    Frac.ofDiv acc.length AllZku1.length ≤
      zku1SoundnessBound u.row members.length pubIo.length rowVars mulVars shoutVars := by
  intro AllZku1 acc
  let S := BinExt320.elems
  let ST_and := tuples S (rowVars + 6)
  let ST_mul := tuples S mulVars
  let ST_shout := tuples S shoutVars
  let P_and := coinPairs ST_and ST_and
  let P_mul := coinPairs ST_mul ST_mul
  let P_shout := coinPairs ST_shout ST_shout
  let P_ms := coinPairs P_mul P_shout
  let P_ams := coinPairs P_and P_ms
  let AllStmt := coinPairs S P_ams
  let AllOpen := coinPairs (List.range (N * 2 ^ u.row.powBits))
    (coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) u.row.shape.wordVars)
        (words u.row.shape.numFibers u.row.shape.queries)))
  change Frac.ofDiv
      ((coinPairs AllStmt AllOpen).filter
        (verifyWithQuery u query claimsOf pfOf andP mulP shoutP pubIoEval
          andTermEval mulTermEval shoutTermEval wcOf wEval)).length
      (coinPairs AllStmt AllOpen).length ≤
    zku1SoundnessBound u.row members.length pubIo.length rowVars mulVars shoutVars
  have hSlen : S.length = 2 ^ 320 := BinExt320.length_elems
  have hQpos : 0 < 2 ^ 320 := Nat.two_pow_pos 320
  have hSTandPos : 0 < ST_and.length := by rw [length_tuples_eq, hSlen]; exact Nat.pow_pos hQpos
  have hSTmulPos : 0 < ST_mul.length := by rw [length_tuples_eq, hSlen]; exact Nat.pow_pos hQpos
  have hSTshoutPos : 0 < ST_shout.length := by rw [length_tuples_eq, hSlen]; exact Nat.pow_pos hQpos
  have hStmtPos : 0 < AllStmt.length := by
    simp only [AllStmt, P_ams, P_ms, P_and, P_mul, P_shout, length_coinPairs, hSlen]
    exact Nat.mul_pos hQpos (Nat.mul_pos (Nat.mul_pos hSTandPos hSTandPos)
      (Nat.mul_pos (Nat.mul_pos hSTmulPos hSTmulPos) (Nat.mul_pos hSTshoutPos hSTshoutPos)))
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
  let TotalErr := pubIo.length * 64 + 4 * (rowVars + 6) + 3 * mulVars + 3 * shoutVars
  let badStmtOf : (BinPcsMember bin320) → Zku1StmtCoin → Bool := fun m cs =>
    let w := extractUniformWitness u P m.wTable
    decide (pubIoPoly c pubIo w cs.1 = zero) &&
      andSumcheckAccepts c w andP cs.2.1.1 cs.2.1.2 &&
      mulSumcheckAccepts c w mulP cs.2.2.1.1 cs.2.2.1.2 &&
      shoutSumcheckAccepts c w shoutP cs.2.2.2.1 cs.2.2.2.2
  have hBadMember : ∀ m ∈ members,
      (AllStmt.filter (badStmtOf m)).length * 2 ^ 320 ≤ TotalErr * AllStmt.length := by
    intro m hm
    let w := extractUniformWitness u P m.wTable
    have hns : ¬ c.Sat pubIo w := hUnsat m hm
    by_cases hpubOk : ∀ (k : Nat) (hk : k < pubIo.length) (hkw : k < c.pubIoWords.length),
        w (c.pubIoWords[k]'hkw) = pubIo[k]'hk
    · by_cases handOk : ∀ r ∈ c.allAndRows, r.Sat w
      · by_cases hmulOk : ∀ r ∈ c.mulRows, r.Sat w
        · have hshoutBad : ¬ ∀ rd ∈ c.allShoutReads, rd.Sat c.shoutTables w := fun hshoutOk =>
            hns ⟨hPubLen, hpubOk, handOk, hmulOk, hshoutOk⟩
          have hsc := shoutRead_zerocheck_sumcheck_sound c w shoutVars hShouts hshoutBad shoutP
          have h1 := pair_filter_snd_le S P_ams
            (fun y => shoutSumcheckAccepts c w shoutP y.2.2.1 y.2.2.2) (badStmtOf m)
            (fun x _ hx => (Bool.and_eq_true _ _ |>.mp hx).2)
          have h2 := pair_filter_snd_le P_and P_ms
            (fun z => shoutSumcheckAccepts c w shoutP z.2.1 z.2.2)
            (fun y => shoutSumcheckAccepts c w shoutP y.2.2.1 y.2.2.2)
            (fun _ _ hy => hy)
          have h3 := pair_filter_snd_le P_mul P_shout
            (fun p => shoutSumcheckAccepts c w shoutP p.1 p.2)
            (fun z => shoutSumcheckAccepts c w shoutP z.2.1 z.2.2)
            (fun _ _ hz => hz)
          have hsub : (AllStmt.filter (badStmtOf m)).length ≤
              (S.length * P_and.length * P_mul.length) *
                (P_shout.filter fun p => shoutSumcheckAccepts c w shoutP p.1 p.2).length := by
            calc (AllStmt.filter (badStmtOf m)).length
                ≤ S.length * (P_ams.filter fun y => shoutSumcheckAccepts c w shoutP y.2.2.1 y.2.2.2).length := h1
              _ ≤ S.length * (P_and.length * (P_ms.filter fun z => shoutSumcheckAccepts c w shoutP z.2.1 z.2.2).length) :=
                  Nat.mul_le_mul_left _ h2
              _ ≤ S.length * (P_and.length * (P_mul.length * (P_shout.filter fun p => shoutSumcheckAccepts c w shoutP p.1 p.2).length)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
              _ = (S.length * P_and.length * P_mul.length) *
                  (P_shout.filter fun p => shoutSumcheckAccepts c w shoutP p.1 p.2).length := by
                  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
          have hlenEq : AllStmt.length = (S.length * P_and.length * P_mul.length) * P_shout.length := by
            have h1 : AllStmt.length = S.length * P_ams.length := length_coinPairs S P_ams
            have h2 : P_ams.length = P_and.length * P_ms.length := length_coinPairs P_and P_ms
            have h3 : P_ms.length = P_mul.length * P_shout.length := length_coinPairs P_mul P_shout
            rw [h1, h2, h3, ← Nat.mul_assoc, ← Nat.mul_assoc]
          rw [hlenEq]
          exact zku1_term_lift _ _ _ _ _ _ TotalErr hsub hsc (by dsimp only [TotalErr]; omega)
        · have hsc := mulRow_zerocheck_sumcheck_sound c w mulVars hMuls hmulOk mulP
          have h1 := pair_filter_snd_le S P_ams
            (fun y => mulSumcheckAccepts c w mulP y.2.1.1 y.2.1.2) (badStmtOf m)
            (fun x _ hx => (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hx).1).2)
          have h2 := pair_filter_snd_le P_and P_ms
            (fun z => mulSumcheckAccepts c w mulP z.1.1 z.1.2)
            (fun y => mulSumcheckAccepts c w mulP y.2.1.1 y.2.1.2)
            (fun _ _ hy => hy)
          have h3 := pair_filter_fst_le P_mul P_shout
            (fun p => mulSumcheckAccepts c w mulP p.1 p.2)
            (fun z => mulSumcheckAccepts c w mulP z.1.1 z.1.2)
            (fun _ _ hz => hz)
          have hsub : (AllStmt.filter (badStmtOf m)).length ≤
              (S.length * P_and.length * P_shout.length) *
                (P_mul.filter fun p => mulSumcheckAccepts c w mulP p.1 p.2).length := by
            calc (AllStmt.filter (badStmtOf m)).length
                ≤ S.length * (P_ams.filter fun y => mulSumcheckAccepts c w mulP y.2.1.1 y.2.1.2).length := h1
              _ ≤ S.length * (P_and.length * (P_ms.filter fun z => mulSumcheckAccepts c w mulP z.1.1 z.1.2).length) :=
                  Nat.mul_le_mul_left _ h2
              _ ≤ S.length * (P_and.length * ((P_mul.filter fun p => mulSumcheckAccepts c w mulP p.1 p.2).length * P_shout.length)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
              _ = (S.length * P_and.length * P_shout.length) *
                  (P_mul.filter fun p => mulSumcheckAccepts c w mulP p.1 p.2).length := by
                  rw [Nat.mul_comm ((P_mul.filter _).length) P_shout.length, ← Nat.mul_assoc, ← Nat.mul_assoc]
          have hlenEq : AllStmt.length = (S.length * P_and.length * P_shout.length) * P_mul.length := by
            have h1 : AllStmt.length = S.length * P_ams.length := length_coinPairs S P_ams
            have h2 : P_ams.length = P_and.length * P_ms.length := length_coinPairs P_and P_ms
            have h3 : P_ms.length = P_mul.length * P_shout.length := length_coinPairs P_mul P_shout
            rw [h1, h2, h3, Nat.mul_comm P_mul.length P_shout.length, ← Nat.mul_assoc, ← Nat.mul_assoc]
          rw [hlenEq]
          exact zku1_term_lift _ _ _ _ _ _ TotalErr hsub hsc (by dsimp only [TotalErr]; omega)
      · have hsc := andRow_zerocheck_sumcheck_sound c w rowVars hRows handOk andP
        have h1 := pair_filter_snd_le S P_ams
          (fun y => andSumcheckAccepts c w andP y.1.1 y.1.2) (badStmtOf m)
          (fun x _ hx => (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp
            (Bool.and_eq_true _ _ |>.mp hx).1).1).2)
        have h2 := pair_filter_fst_le P_and P_ms
          (fun p => andSumcheckAccepts c w andP p.1 p.2)
          (fun y => andSumcheckAccepts c w andP y.1.1 y.1.2)
          (fun _ _ hy => hy)
        have hsub : (AllStmt.filter (badStmtOf m)).length ≤
            (S.length * P_ms.length) *
              (P_and.filter fun p => andSumcheckAccepts c w andP p.1 p.2).length := by
          calc (AllStmt.filter (badStmtOf m)).length
              ≤ S.length * (P_ams.filter fun y => andSumcheckAccepts c w andP y.1.1 y.1.2).length := h1
            _ ≤ S.length * ((P_and.filter fun p => andSumcheckAccepts c w andP p.1 p.2).length * P_ms.length) :=
                Nat.mul_le_mul_left _ h2
            _ = (S.length * P_ms.length) *
                (P_and.filter fun p => andSumcheckAccepts c w andP p.1 p.2).length := by
                rw [Nat.mul_comm ((P_and.filter _).length) P_ms.length, ← Nat.mul_assoc]
        have hlenEq : AllStmt.length = (S.length * P_ms.length) * P_and.length := by
          have h1 : AllStmt.length = S.length * P_ams.length := length_coinPairs S P_ams
          have h2 : P_ams.length = P_and.length * P_ms.length := length_coinPairs P_and P_ms
          rw [h1, h2, Nat.mul_comm P_and.length P_ms.length, ← Nat.mul_assoc]
        rw [hlenEq]
        exact zku1_term_lift _ _ _ _ _ _ TotalErr hsub hsc (by dsimp only [TotalErr]; omega)
    · have hpub := pubIoPoly_roots_le c pubIo hPubLen w hpubOk
      have hsub := pair_filter_fst_le S P_ams
        (fun γ => decide (pubIoPoly c pubIo w γ = zero)) (badStmtOf m)
        (fun x _ hx => (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp
          (Bool.and_eq_true _ _ |>.mp hx).1).1).1)
      have hlenEq : AllStmt.length = S.length * P_ams.length := length_coinPairs _ _
      rw [hlenEq, hSlen]
      have hle : pubIo.length * 64 - 1 ≤ TotalErr := by omega
      generalize P_ams.length = P2 at hsub ⊢
      generalize (2 : Nat) ^ 320 = Q
      calc (AllStmt.filter (badStmtOf m)).length * Q
          ≤ ((S.filter fun γ => decide (pubIoPoly c pubIo w γ = zero)).length * P2) * Q :=
            Nat.mul_le_mul_right _ hsub
        _ ≤ ((pubIo.length * 64 - 1) * P2) * Q :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpub)
        _ ≤ (TotalErr * P2) * Q :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)
        _ = TotalErr * (Q * P2) := by ac_rfl
  let badStmtAll : Zku1StmtCoin → Bool := fun cs => members.any fun m => badStmtOf m cs
  have hBadAll : (AllStmt.filter badStmtAll).length * 2 ^ 320 ≤
      members.length * (TotalErr * AllStmt.length) :=
    length_filter_any_mul_le AllStmt members badStmtOf (2 ^ 320)
      (TotalErr * AllStmt.length) hBadMember
  have hGoodOpen : ∀ cs ∈ AllStmt, badStmtAll cs = false →
      (AllOpen.filter fun cOpen =>
        verifyWithQuery u query claimsOf pfOf andP mulP shoutP pubIoEval
          andTermEval mulTermEval shoutTermEval wcOf wEval (cs, cOpen)).length *
          2 ^ u.row.openingBits ≤ 1 * AllOpen.length := by
    intro cs _ hgood
    by_cases hstmt :
        (decide (pubIoEval cs.1 = zero) &&
          decide (scRun (andP cs.2.1.1) (fun _ => 3) [] zero cs.2.1.2 =
            some (andTermEval cs.2.1.1 cs.2.1.2)) &&
          decide (scRun (mulP cs.2.2.1.1) (fun _ => 2) [] zero cs.2.2.1.2 =
            some (mulTermEval cs.2.2.1.1 cs.2.2.1.2)) &&
          decide (scRun (shoutP cs.2.2.2.1) (fun _ => 2) [] zero cs.2.2.2.2 =
            some (shoutTermEval cs.2.2.2.1 cs.2.2.2.2))) = true
    · have hfalseClaims : ∀ m ∈ members,
          (∃ cl ∈ claimsOf cs, ¬ cl.Holds (committedBitTable m.wTable)) ∨
          ∃ wc ∈ wcOf cs, wc.2 ≠ wordTrue m.wTable wc.1 := by
        intro m hm
        refine Classical.byContradiction fun hno => ?_
        have hallCl : ∀ cl ∈ claimsOf cs, cl.Holds (committedBitTable m.wTable) := fun cl hcl =>
          Classical.byContradiction fun hnh => hno (.inl ⟨cl, hcl, hnh⟩)
        have hallWords : ∀ wc ∈ wcOf cs, wc.2 = wordTrue m.wTable wc.1 := fun wc hwc =>
          Classical.byContradiction fun hnh => hno (.inr ⟨wc, hwc, hnh⟩)
        obtain ⟨hPubEq, hAndEq, hMulEq, hShoutEq⟩ := hBinding cs m hm hallCl hallWords
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hstmt
        obtain ⟨⟨⟨hS1, hS2⟩, hS3⟩, hS4⟩ := hstmt
        have hbm : badStmtOf m cs = true := by
          have hp : decide (pubIoPoly c pubIo (extractUniformWitness u P m.wTable) cs.1 = zero) = true :=
            decide_eq_true (by rw [← hPubEq]; exact hS1)
          have ha : andSumcheckAccepts c (extractUniformWitness u P m.wTable) andP cs.2.1.1 cs.2.1.2 = true :=
            decide_eq_true (by rw [← hAndEq]; exact hS2)
          have hm' : mulSumcheckAccepts c (extractUniformWitness u P m.wTable) mulP cs.2.2.1.1 cs.2.2.1.2 = true :=
            decide_eq_true (by rw [← hMulEq]; exact hS3)
          have hsh : shoutSumcheckAccepts c (extractUniformWitness u P m.wTable) shoutP cs.2.2.2.1 cs.2.2.2.2 = true :=
            decide_eq_true (by rw [← hShoutEq]; exact hS4)
          show decide (pubIoPoly c pubIo (extractUniformWitness u P m.wTable) cs.1 = zero) &&
            andSumcheckAccepts c (extractUniformWitness u P m.wTable) andP cs.2.1.1 cs.2.1.2 &&
            mulSumcheckAccepts c (extractUniformWitness u P m.wTable) mulP cs.2.2.1.1 cs.2.2.1.2 &&
            shoutSumcheckAccepts c (extractUniformWitness u P m.wTable) shoutP cs.2.2.2.1 cs.2.2.2.2 = true
          rw [hp, ha, hm', hsh]; rfl
        have hall : badStmtAll cs = true := List.any_eq_true.mpr ⟨m, hm, hbm⟩
        rw [hgood] at hall
        exact absurd hall (by decide)
      let localMembers := members.map (reweight cs)
      have finals : localMembers.map BinPcsMember.trueFinal = members.map BinPcsMember.trueFinal := by
        unfold localMembers
        rw [List.map_map]
        exact List.map_congr_left fun m hm => (hMembers cs m hm).2.1
      have honest : ∀ m ∈ localMembers, m.Honest u.row.shape (claimsOf cs) (wcOf cs)
          (finalEvalOf u.row.finalVars) (wEval cs) := by
        intro localM inside
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp inside
        exact (hMembers cs m hm).2.2
      have notTrue : ∀ m ∈ localMembers,
          (∃ cl ∈ claimsOf cs, ¬ cl.Holds (committedBitTable m.wTable)) ∨
          ∃ wc ∈ wcOf cs, wc.2 ≠ wordTrue m.wTable wc.1 := by
        intro localM inside
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp inside
        rw [(hMembers cs m hm).1]
        exact hfalseClaims m hm
      have hopen := hValid.1 bin320 hValid.2.2.2.2.2 N hN (claimsOf cs) (wcOf cs)
        (hCapacity cs) (hclLen cs) (laneEvalsOf (pfOf cs))
        (ringPOf u.row (claimsOf cs) ((wcOf cs).map Prod.snd) (pfOf cs))
        (finalOf (pfOf cs)) (finalEvalOf u.row.finalVars) (wEval cs)
        (query cs)
        traceCollision localMembers honest (by rw [finals]; exact hquery cs) notTrue hnocoll
      have hsub : (AllOpen.filter fun cOpen =>
            verifyWithQuery u query claimsOf pfOf andP mulP shoutP pubIoEval
              andTermEval mulTermEval shoutTermEval wcOf wEval (cs, cOpen)).length ≤
          (AllOpen.filter (powWithQuery u.row (query cs) (claimsOf cs) (pfOf cs) (wcOf cs) (wEval cs))).length :=
        length_filter_mono _ _ _ fun cOpen _ hv =>
          (Bool.and_eq_true _ _ |>.mp hv).2
      have hopenPos : Frac.ofDiv
          (AllOpen.filter (powWithQuery u.row (query cs) (claimsOf cs) (pfOf cs) (wcOf cs) (wEval cs))).length AllOpen.length =
          ⟨(AllOpen.filter (powWithQuery u.row (query cs) (claimsOf cs) (pfOf cs) (wcOf cs) (wEval cs))).length,
            AllOpen.length, hOpenPos⟩ := by
        unfold Frac.ofDiv
        split
        · rfl
        · next h => exact absurd hOpenPos h
      change Frac.ofDiv
          (AllOpen.filter (powWithQuery u.row (query cs) (claimsOf cs) (pfOf cs) (wcOf cs) (wEval cs))).length AllOpen.length ≤
        Frac.twoNeg u.row.openingBits at hopen
      rw [hopenPos, Frac.le_def] at hopen
      simp only [Frac.twoNeg] at hopen
      exact Nat.le_trans (Nat.mul_le_mul_right _ hsub) hopen
    · have hempty : AllOpen.filter (fun cOpen =>
          verifyWithQuery u query claimsOf pfOf andP mulP shoutP pubIoEval
            andTermEval mulTermEval shoutTermEval wcOf wEval (cs, cOpen)) = [] :=
        List.filter_eq_nil_iff.mpr fun cOpen _ hv =>
          hstmt (Bool.and_eq_true _ _ |>.mp hv).1
      rw [hempty, List.length_nil, Nat.zero_mul]
      exact Nat.zero_le _
  have hTwo := two_stage_weighted_le AllStmt AllOpen badStmtAll
    (verifyWithQuery u query claimsOf pfOf andP mulP shoutP pubIoEval
      andTermEval mulTermEval shoutTermEval wcOf wEval)
    ((AllStmt.filter badStmtAll).length) 1 (2 ^ u.row.openingBits) (Nat.le_refl _) hGoodOpen
  have hB1Q : (AllStmt.filter badStmtAll).length * 2 ^ 320 ≤
      (members.length * TotalErr) * AllStmt.length := by
    rw [Nat.mul_assoc]; exact hBadAll
  unfold zku1SoundnessBound
  exact zku1_ofDiv_le _ _ _ _ _ _ _ _ (length_coinPairs AllStmt AllOpen) hAllPos
    (Nat.two_pow_pos 320) hTwo hB1Q

include hValid hPubLen hRows hMuls hShouts hN hclLen hnocoll in
omit [Permutation] in
/-- The joint count for any one query relation at each statement transcript.
The affine bound must hold of this relation, including when it pools reads
from executions under different permutations. -/
theorem unsat_with_query
    (query : Zku1StmtCoin → QueryRelation)
    (hquery : ∀ cs η α, CWYZ26_AffineBaseFoldSound bin320 u.row.shape
      (query cs η α) (members.map BinPcsMember.trueFinal) traceCollision)
    (wcOf : Zku1StmtCoin → Option (WordClaimOn E))
    (wEval : Zku1StmtCoin → E → E → List E → E)
    (hCapacity : ∀ cs, (claimsOf cs).length + wordCount (wcOf cs) ≤ Row.maxClaims)
    (hBinding : Zku1MemberBinding u c P pubIo claimsOf pubIoEval
      andTermEval mulTermEval shoutTermEval wcOf members)
    (hMembers : ∀ cs, ∀ m ∈ members,
      m.Honest u.row.shape (claimsOf cs) (wcOf cs) (finalEvalOf u.row.finalVars) (wEval cs))
    (hUnsat : ∀ m ∈ members, ¬ c.Sat pubIo (extractUniformWitness u P m.wTable)) :
    let AllZku1 := zku1CoinSpace u.row N rowVars mulVars shoutVars
    let acc := AllZku1.filter (verifyWithQuery u query claimsOf pfOf andP mulP shoutP pubIoEval
      andTermEval mulTermEval shoutTermEval wcOf wEval)
    Frac.ofDiv acc.length AllZku1.length ≤
      zku1SoundnessBound u.row members.length pubIo.length rowVars mulVars shoutVars := by
  exact unsat_with_reweight u hValid c P pubIo hPubLen rowVars hRows mulVars hMuls shoutVars hShouts
    N hN claimsOf pfOf andP mulP shoutP pubIoEval andTermEval mulTermEval shoutTermEval hclLen
    traceCollision hnocoll members query hquery wcOf wEval hCapacity hBinding
    (fun _ m => m) (fun cs m hm => ⟨rfl, rfl, hMembers cs m hm⟩) hUnsat

include hValid hPubLen hRows hMuls hShouts hN hclLen hnocoll hbf in
/-- **Composed `ZKU1` unsoundness bound (`uniformZkVerify_unsat_prob_le_words`):**
if NO committed stage-0 table in the `[CWYZ26]` list `members` projects via `extractUniformWitness`
to a witness satisfying all four clauses of `c.Sat pubIo`, and no Merkle/sponge `traceCollision`
occurs, then the `ZKU1` verifier accepts on at most
`zku1SoundnessBound u.row members.length pubIo.length rowVars mulVars shoutVars`
of the joint statement-and-opening coin space `zku1CoinSpace u.row N rowVars mulVars shoutVars`! -/
theorem uniformZkVerify_unsat_prob_le_words
    (wcOf : Zku1StmtCoin → Option (WordClaimOn E))
    (wEval : Zku1StmtCoin → E → E → List E → E)
    (hCapacity : ∀ cs, (claimsOf cs).length + wordCount (wcOf cs) ≤ Row.maxClaims)
    (hBinding : Zku1MemberBinding u c P pubIo claimsOf pubIoEval
      andTermEval mulTermEval shoutTermEval wcOf members)
    (hMembers : ∀ cs, ∀ m ∈ members,
      m.Honest u.row.shape (claimsOf cs) (wcOf cs) (finalEvalOf u.row.finalVars) (wEval cs))
    (hUnsat : ∀ m ∈ members, ¬ c.Sat pubIo (extractUniformWitness u P m.wTable)) :
    let AllZku1 := zku1CoinSpace u.row N rowVars mulVars shoutVars
    let acc := AllZku1.filter (zku1VerifyAtWords u root claimsOf pfOf andP mulP shoutP pubIoEval
      andTermEval mulTermEval shoutTermEval wcOf wEval)
    Frac.ofDiv acc.length AllZku1.length ≤
      zku1SoundnessBound u.row members.length pubIo.length rowVars mulVars shoutVars := by
  exact unsat_with_query u hValid c P pubIo hPubLen rowVars hRows mulVars hMuls shoutVars hShouts
    N hN claimsOf pfOf andP mulP shoutP pubIoEval andTermEval mulTermEval shoutTermEval hclLen
    traceCollision hnocoll members
    (fun cs => baseFoldOf (.turboShake u.row.target.digestBytes) u.row root (pfOf cs))
    hbf wcOf wEval hCapacity hBinding hMembers hUnsat

include hValid hPubLen hRows hMuls hShouts hN hK hclLen hBind hnocoll hhonest hbf in
/-- **Composed `ZKU1` unsoundness bound (`uniformZkVerify_unsat_prob_le`):**
if NO committed stage-0 table in the `[CWYZ26]` list `members` projects via `extractUniformWitness`
to a witness satisfying all four clauses of `c.Sat pubIo`, and no Merkle/sponge `traceCollision`
occurs, then the `ZKU1` verifier accepts on at most
`zku1SoundnessBound u.row members.length pubIo.length rowVars mulVars shoutVars`
of the joint statement-and-opening coin space `zku1CoinSpace u.row N rowVars mulVars shoutVars`! -/
theorem uniformZkVerify_unsat_prob_le
    (hUnsat : ∀ m ∈ members, ¬ c.Sat pubIo (extractUniformWitness u P m.wTable)) :
    let AllZku1 := zku1CoinSpace u.row N rowVars mulVars shoutVars
    let acc := AllZku1.filter (zku1VerifyAt u root claimsOf pfOf andP mulP shoutP pubIoEval
      andTermEval mulTermEval shoutTermEval)
    Frac.ofDiv acc.length AllZku1.length ≤
      zku1SoundnessBound u.row members.length pubIo.length rowVars mulVars shoutVars := by
  exact uniformZkVerify_unsat_prob_le_words u hValid c P pubIo hPubLen rowVars hRows
    mulVars hMuls shoutVars hShouts root N hN claimsOf pfOf andP mulP shoutP pubIoEval
    andTermEval mulTermEval shoutTermEval hclLen traceCollision hnocoll members hbf
    (fun _ => none) (fun cs => wEvalOf (claimsOf cs)) hK
    (fun cs m _ ht _ => hBind cs m.wTable ht) hhonest hUnsat

include hValid hPubLen hRows hMuls hShouts hN hK hclLen hBind hnocoll hhonest hbf in
/-- **Master `ZKU1` Knowledge-Extraction Bridge (`uniformZkVerify_sound_extracts_sat`):**
off `zku1SoundnessBound` (`verify_opening_sound`'s `2^-openingBits` under `[CWYZ26]` + `¬ traceCollision`
plus the `GF(2^320)` `pubIoWords`, AND-row, `IntMul`, and `SelfShout` sumcheck bounds), acceptance
above `zku1SoundnessBound` extracts an explicit stage-0 table `m ∈ members` whose unmasked `dataRows`
projection `w := extractUniformWitness u P m.wTable` satisfies **`SlabCircuit.Sat c pubIo w`**. -/
theorem uniformZkVerify_sound_extracts_sat
    (hAboveBound :
      let AllZku1 := zku1CoinSpace u.row N rowVars mulVars shoutVars
      let acc := AllZku1.filter (zku1VerifyAt u root claimsOf pfOf andP mulP shoutP pubIoEval
        andTermEval mulTermEval shoutTermEval)
      zku1SoundnessBound u.row members.length pubIo.length rowVars mulVars shoutVars <
        Frac.ofDiv acc.length AllZku1.length) :
    ∃ m ∈ members, c.Sat pubIo (extractUniformWitness u P m.wTable) := by
  refine Classical.byContradiction fun hno => ?_
  exact Frac.not_le_of_lt hAboveBound
    (uniformZkVerify_unsat_prob_le u hValid c P pubIo hPubLen rowVars hRows mulVars hMuls
      shoutVars hShouts root N hN claimsOf pfOf andP mulP shoutP pubIoEval
      andTermEval mulTermEval shoutTermEval hK hclLen hBind traceCollision hnocoll members
      hhonest hbf fun m hm hsat => hno ⟨m, hm, hsat⟩)

include hValid hPubLen hRows hMuls hShouts hN hK hclLen hBind hnocoll hhonest hbf in
/-- Existential witness form `∃ w : Nat → BitVec 64, c.Sat pubIo w`. -/
theorem uniformZkVerify_sound_exists_sat
    (hAboveBound :
      let AllZku1 := zku1CoinSpace u.row N rowVars mulVars shoutVars
      let acc := AllZku1.filter (zku1VerifyAt u root claimsOf pfOf andP mulP shoutP pubIoEval
        andTermEval mulTermEval shoutTermEval)
      zku1SoundnessBound u.row members.length pubIo.length rowVars mulVars shoutVars <
        Frac.ofDiv acc.length AllZku1.length) :
    ∃ w : Nat → BitVec 64, c.Sat pubIo w :=
  let ⟨m, _, hsat⟩ := uniformZkVerify_sound_extracts_sat u hValid c P pubIo hPubLen rowVars hRows
    mulVars hMuls shoutVars hShouts root N hN claimsOf pfOf andP mulP shoutP pubIoEval
    andTermEval mulTermEval shoutTermEval hK hclLen hBind traceCollision hnocoll
    members hhonest hbf hAboveBound
  ⟨extractUniformWitness u P m.wTable, hsat⟩

end Zku1Bridge

/-- Direct bridge from running `BinPcsVerify.verify (.turboShake u.row.target.digestBytes) u.row root claims pf t = .ok ()` to `binPcsPowAccepts`. -/
theorem verify_ok_implies_binPcsPowAccepts [Permutation] (u : UniformPlanSpec) (root : Bytes)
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

/-- Concrete `SLBC` v2 circuit exercising ALL four `SlabCircuit.Sat` clauses: `pubIoWords`,
`UniformRowBlock`, flat `andRow`, 64×64→128-bit `mulRow` (`w[3] * w[4] = w[9] + 2^64 * w[10]`),
and `ShoutReadRow` (`table 0` of 2 entries: `[100, 200]`, reading `w[11] = table[w[10]]`). -/
def toothFullCircuit : SlabCircuit where
  numWords := 12
  pubIoWords := [0]
  andRows := [⟨SlabLin.word 6, SlabLin.word 7, SlabLin.word 8⟩]
  mulRows := [⟨SlabLin.word 3, SlabLin.word 4, SlabLin.word 9, SlabLin.word 10⟩]
  shoutTables := [⟨1, 1, .publicTable [[100#64], [200#64]]⟩]
  shoutReads := [⟨0, SlabLin.word 10, [SlabLin.word 11]⟩]
  blocks := [toothBlock]

def toothFullHonestW : Nat → BitVec 64
  | 9 => 42#64
  | 10 => 0#64
  | 11 => 100#64
  | i => toothHonestW i

def toothBrokenMulW : Nat → BitVec 64 := fun i => if i = 9 then 41#64 else toothFullHonestW i

def toothBrokenShoutW : Nat → BitVec 64 := fun i => if i = 11 then 101#64 else toothFullHonestW i

theorem toothFullCircuit_allShoutReads :
    toothFullCircuit.allShoutReads = [⟨0, SlabLin.word 10, [SlabLin.word 11]⟩] := by decide

theorem toothFullCircuit_wf : toothFullCircuit.WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro idx h; rw [List.mem_singleton.mp h]; decide
  · intro r hr
    simp only [toothFullCircuit, SlabCircuit.allAndRows, toothBlock, UniformRowBlock.unrollAnd,
      UniformRowBlock.instAnd, UniformRowBlock.instLin, UniformRowBlock.termConst,
      SlabLin.word, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_⟩ <;> intro t ht <;> simp at ht <;> rcases ht with ⟨rfl, _⟩ <;> decide
  · intro r hr
    rw [List.mem_singleton.mp hr]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro t ht <;> simp [SlabLin.word] at ht <;>
      rcases ht with ⟨rfl, _⟩ <;> decide
  · intro t ht
    rw [List.mem_singleton.mp ht]
    refine ⟨by decide, by decide, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  · intro rd hrd
    rw [toothFullCircuit_allShoutReads, List.mem_singleton] at hrd
    subst hrd
    refine ⟨by decide, fun t ht => ?_, fun v hv t ht => ?_⟩
    · simp [SlabLin.word] at ht; rcases ht with ⟨rfl, _⟩; decide
    · rw [List.mem_singleton.mp hv] at ht; simp [SlabLin.word] at ht; rcases ht with ⟨rfl, _⟩; decide

theorem toothFullHonestW_sat : toothFullCircuit.Sat [3#64] toothFullHonestW := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro k hk hkw
    have hk0 : k = 0 := by simp [toothFullCircuit] at hkw; omega
    subst hk0; rfl
  · intro r hr
    have hsat := toothHonestW_sat.2.2.1 r hr
    have heq : ∀ i < 9, toothHonestW i = toothFullHonestW i := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hwf9 : ∀ row ∈ toothCircuit.allAndRows, row.Bounded 9 := by
      intro row hrow
      simp only [toothCircuit, SlabCircuit.allAndRows, toothBlock, UniformRowBlock.unrollAnd,
        UniformRowBlock.instAnd, UniformRowBlock.instLin, UniformRowBlock.termConst,
        SlabLin.word, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl | rfl <;>
        refine ⟨?_, ?_, ?_⟩ <;> intro t ht <;> simp at ht <;> rcases ht with ⟨rfl, _⟩ <;> decide
    have hb := hwf9 r hr
    unfold SlabAndRow.Sat at hsat ⊢
    rw [← slabLin_eval_congr hb.1 heq, ← slabLin_eval_congr hb.2.1 heq,
      ← slabLin_eval_congr hb.2.2 heq]
    exact hsat
  · intro r hr
    rw [List.mem_singleton.mp hr]
    unfold SlabMul64Row.Sat; decide
  · intro rd hrd
    rw [toothFullCircuit_allShoutReads, List.mem_singleton] at hrd
    subst hrd
    refine ⟨⟨1, 1, .publicTable [[100#64], [200#64]]⟩, rfl, rfl, by decide, fun j hj => ?_⟩
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    show (SlabLin.word 11).eval toothFullHonestW =
      ShoutTableDecl.entryWord ⟨1, 1, .publicTable [[100#64], [200#64]]⟩ toothFullHonestW
        ((SlabLin.word 10).eval toothFullHonestW).toNat 0
    decide

/-- **Negative security tooth for `mulRows` & `allShoutReads` (`tooth_broken_mul_or_shout_rejected`):**
on `toothFullCircuit`, the honest witness satisfies all four `Sat` clauses, while breaking the
64×64→128-bit `mulRow` (`7 * 6 ≠ 41`) yields a nonzero `IntMulExponent` defect and at most
`3 / 2^320` acceptance, and breaking the `ShoutReadRow` (`table[0] = 100 ≠ 101`) yields a nonzero
`Shout` defect and at most `21 / 2^320` acceptance. -/
theorem tooth_broken_mul_or_shout_rejected (mulP shoutP : List E → List E → UniPoly E) :
    let S := BinExt320.elems
    let ST1 := tuples S 1
    let ST7 := tuples S 7
    toothFullCircuit.Sat [3#64] toothFullHonestW ∧
    (¬ toothFullCircuit.Sat [3#64] toothBrokenMulW ∧
     mulDefectTab toothFullCircuit toothBrokenMulW 0 ≠ zero ∧
     ((coinPairs ST1 ST1).filter fun p =>
       mulSumcheckAccepts toothFullCircuit toothBrokenMulW mulP p.1 p.2).length * 2 ^ 320 ≤
       3 * (coinPairs ST1 ST1).length) ∧
    (¬ toothFullCircuit.Sat [3#64] toothBrokenShoutW ∧
     shoutDefectTab toothFullCircuit toothBrokenShoutW 1 ≠ zero ∧
     ((coinPairs ST7 ST7).filter fun p =>
       shoutSumcheckAccepts toothFullCircuit toothBrokenShoutW shoutP p.1 p.2).length * 2 ^ 320 ≤
       21 * (coinPairs ST7 ST7).length) := by
  intro S ST1 ST7
  have hMulBad : ¬ ∀ r ∈ toothFullCircuit.mulRows, r.Sat toothBrokenMulW := by
    intro hall
    have h0 := hall _ (List.mem_singleton.mpr rfl)
    revert h0; unfold SlabMul64Row.Sat; decide
  have hMulNotSat : ¬ toothFullCircuit.Sat [3#64] toothBrokenMulW := fun h => hMulBad h.2.2.2.1
  have hMulDef : mulDefectTab toothFullCircuit toothBrokenMulW 0 ≠ zero := by
    intro hz
    exact hMulBad fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact (mulDefectTab_zero_iff toothFullCircuit toothBrokenMulW 0 (by decide)).mp hz
  have hMulSc := mulRow_zerocheck_sumcheck_sound toothFullCircuit toothBrokenMulW 1
    (by decide) hMulBad mulP
  have hShoutBad : ¬ ∀ rd ∈ toothFullCircuit.allShoutReads,
      rd.Sat toothFullCircuit.shoutTables toothBrokenShoutW := by
    intro hall
    have h0 : ⟨0, SlabLin.word 10, [SlabLin.word 11]⟩ ∈ toothFullCircuit.allShoutReads := by decide
    obtain ⟨decl, htab, _, _, hvals⟩ := hall _ h0
    simp only [toothFullCircuit, List.getElem?_cons_zero, Option.some.injEq] at htab
    subst htab
    have hv := hvals 0 (by decide)
    revert hv; decide
  have hShoutNotSat : ¬ toothFullCircuit.Sat [3#64] toothBrokenShoutW := fun h => hShoutBad h.2.2.2.2
  have hShoutDef : shoutDefectTab toothFullCircuit toothBrokenShoutW 1 ≠ zero := by decide +kernel
  have hShoutSc := shoutRead_zerocheck_sumcheck_sound toothFullCircuit toothBrokenShoutW 7
    (by decide) hShoutBad shoutP
  exact ⟨toothFullHonestW_sat,
    ⟨hMulNotSat, hMulDef, hMulSc⟩,
    ⟨hShoutNotSat, hShoutDef, hShoutSc⟩⟩

/-- Concrete non-vacuous `SlabPlan` mapping witness word `i`, bit `b` directly to `64 * i + b`. -/
def toothDirectPlan : SlabPlan where
  wordPos := fun i b => 64 * i + b
  projections := []
  mulSlots := []
  mulPos := fun _ _ _ => 0
  reads := []
  columns := []
  arenaPos := fun _ _ _ => 0
  addrPos := fun _ _ _ => 0
  valPos := fun _ _ _ => 0

/-- Concrete `UniformPlanSpec` (`wordVars = 12`, `f0 = 5`) for `tooth_zku1ClaimBinding_witness`. -/
def toothUniformSpec : UniformPlanSpec where
  row := ⟨18, .classical128, 6, [5], 7, 21, 140289, 1278, 48597, 59⟩
  uniformRows := 16
  padBits := 6

/-- **Concrete `Zku1ClaimBinding` Witness (`tooth_zku1ClaimBinding_witness`):**
instantiates `zku1ClaimBinding_of_witnessBitClaims` on `toothFullCircuit` (with `pubIo`,
`UniformRowBlock`, flat `andRow`, `mulRow`, and `shoutRead`) with zero undischarged assumptions. -/
theorem tooth_zku1ClaimBinding_witness (codeTable₀ : Nat → GF2_64) :
    let w₀ := extractUniformWitness toothUniformSpec toothDirectPlan codeTable₀
    Zku1ClaimBinding toothUniformSpec toothFullCircuit toothDirectPlan [3#64]
      (fun _ => witnessBitClaims toothUniformSpec toothDirectPlan toothFullCircuit.numWords codeTable₀)
      (pubIoPoly toothFullCircuit [3#64] w₀)
      (fun τ ρ => evalMle (andSumcheckTerms toothFullCircuit w₀ τ) ρ)
      (fun τ ρ => evalMle (mulSumcheckTerms toothFullCircuit w₀ τ) ρ)
      (fun τ ρ => evalMle (shoutSumcheckTerms toothFullCircuit w₀ τ) ρ) :=
  zku1ClaimBinding_of_witnessBitClaims toothUniformSpec (by decide)
    toothFullCircuit toothFullCircuit_wf toothDirectPlan
    (fun i hi b hb => by
      dsimp only [toothDirectPlan, toothUniformSpec, toothFullCircuit] at hi ⊢
      have : (64 * i + b) / 64 = i := by omega
      rw [this]; show i < 2 ^ (18 - 6); omega)
    [3#64] rfl codeTable₀
    (fun _ => witnessBitClaims toothUniformSpec toothDirectPlan toothFullCircuit.numWords codeTable₀)
    (fun _ _ h => h)

/-- A full batch of bit claims leaves no slot for the folded mask bank. -/
#tooth bank_exceeds_full_batch : ∀ (claims : List (Claim E)) (wc : WordClaimOn E),
    claims.length = Row.maxClaims →
      claims.length + wordCount (none : Option (WordClaimOn E)) ≤ Row.maxClaims ∧
      ¬ claims.length + wordCount (some wc) ≤ Row.maxClaims := by
  intro claims wc h
  rw [h, wordCount, wordCount]
  omega

#assert_std_axioms bank_exceeds_full_batch UniformPlanSpec.tableIndex_codeIndex UniformPlanSpec.codeIndex_tableIndex
  UniformPlanSpec.codeIndex_lt extractUniformWitness_mask_invariant andDefectTab_row_zero_iff
  cubeSum_andSumcheckTerms_eq_mle andRow_zerocheck_sumcheck_sound pubIoPoly_roots_le
  mulDefectTab_zero_iff mulRow_zerocheck_sumcheck_sound
  shoutReadDefectList_zero_iff shoutRead_zerocheck_sumcheck_sound
  zku1ClaimBinding_of_witnessBitClaims
  unsat_with_reweight unsat_with_query uniformZkVerify_unsat_prob_le_words uniformZkVerify_unsat_prob_le uniformZkVerify_sound_extracts_sat
  uniformZkVerify_sound_exists_sat verify_ok_implies_binPcsPowAccepts
  toothHonestW_sat tooth_forged_pubio_or_broken_and_row_rejected
  toothFullCircuit_wf toothFullHonestW_sat tooth_broken_mul_or_shout_rejected
  tooth_zku1ClaimBinding_witness

end Dsig.Spine.UniformZkVerifySound
