import Dsig.ConcreteSecurity.BinPcsPlan

/-!
# `Dsig.Spine.SheetpanIvcBridge` — the `dsig-sheetpan` step opening (`bit_vars = 28, Q = 116, pow_bits = 20`)

Instantiates the `BinPcs` model of `Dsig.Spine.Batch` / `Dsig.Spine.BinPcsBridge` at the deployed
self-recursive `dsig-sheetpan` IVC step parameters (`crates/dsig-sheetpan/src/circuit_layout.rs`,
`build_step_pcs_params`: `STEP_BIT_VARS = 28`, `STEP_LOG_INV_RATE = 3`, `fold_schedule = [6, 4]`,
`STEP_FINAL_VARS = 12`, `STEP_POW_BITS = 20`, `STEP_Q = 116`, `Classical128`), as a plan row
`sheetpanRow` with the proximity witness the accounting's search gives that shape
(`agreement = 374561`, `(m, D) = (5751, 348857)`):

1. **The accounting at the step (`sheetpan_meets`, `sheetpan_queries_116_minimal`,
   `sheetpan_pow_required_for_q116`).** The step's shape is valid, `[CWYZ26]` Theorem 4.10 holds at
   every one of its `10` folds, its round-by-round error is at most `2^-192` and its classical ROM
   envelope at most `2^-128`; one query fewer, or one grinding bit fewer, misses.
2. **The step's opening (`sheetpan_binPcs_pow_opening_sound`).** `Row.openingSound_of_meets` at the
   step: over the joint `(PoW word × verifier coins)` space, for any committed word whose list
   members all fail some claim, the step verifier accepts on at most `2^-184`.
3. **Constructive Framed-XOF Collision Witness (`encodeFramed_inj`, `FramedXofCollision`,
   `framed_xof_binding_or_collision`, `unframed_concat_allows_boundary_ambiguity`)**:
   length-prefixed transcript framing (`le64(label.len) || label || le64(data.len) || data`,
   `transcript_tape.rs`) is injective, so equal sponge digests for distinct `(label, data)` pairs
   exhibit a `FramedXofCollision` witness without assuming hash injectivity.
4. **Explicit `Q`-Query Union Budget (`sheetpan_q_query_union_bound`)**: the step's round-by-round
   error with an explicit `Q_ro`-query union factor over `H + 1` heights.
-/

namespace Dsig.Spine

set_option autoImplicit false

open Dsig.ConcreteSecurity
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

section SheetpanParams

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

/-- The old `SpineStep` opening (`circuit_layout.rs` `build_step_pcs_params`, which no prover
calls; the recursion opens at `recursionRows` below) as a plan row: `bit_vars = 28`, `Classical128`,
rate `1/8`, folds `[6, 4]`, `2^12` final coefficients, `20` grinding bits, query agreement
`374561 / 2^20`, interpolation pair `(5751, 348857)`, `116` queries. -/
def sheetpanRow : Row := ⟨28, .classical128, 3, [6, 4], 12, 20, 374561, 5751, 348857, 116⟩

/-- The step's opening shape. -/
def sheetpanShape : BinPcsShape := sheetpanRow.shape

/-- **The step meets `Classical128`**: a valid shape, Theorem 4.10 at every fold with the witness,
round-by-round error `≤ 2^-192`, classical ROM envelope `≤ 2^-128` at `t = 2^64`. -/
theorem sheetpan_meets : sheetpanRow.meets = true := by decide +kernel

/-- **Query minimality**: at `115` queries the step misses its level or its target. -/
theorem sheetpan_queries_116_minimal : sheetpanRow.tight = true := by decide +kernel

/-- The step with one grinding bit fewer. -/
def sheetpanRowPow19 : Row := ⟨28, .classical128, 3, [6, 4], 12, 19, 374561, 5751, 348857, 116⟩

/-- **Grinding is needed**: with `19` grinding bits at `116` queries the step misses. -/
theorem sheetpan_pow_required_for_q116 : sheetpanRowPow19.levelOk = false := by
  decide +kernel

/-- The step's round-by-round error is at most `2^-192`. -/
theorem sheetpan_rbr_error_le_192 : sheetpanRow.rbr ≤ Frac.twoNeg 192 :=
  Row.rbr_le_of_meets sheetpan_meets

/-- The step's classical ROM envelope at `t = 2^64` is at most `2^-128`. -/
theorem sheetpan_classical128_pow_sound : classicalEnvelopeAt 384 sheetpanRow.rbr ≤ Frac.twoNeg 128 := by
  rw [← Row.soundness_of_classical rfl]
  exact Row.soundness_le_of_meets sheetpan_meets

end SheetpanParams

/-! ## Constructive Framed-XOF Collision Witness -/

section FramedXof

/-- Exact length-prefixed transcript framing matching `dsig_field::Transcript::absorb(label, data)`:
`le64(label.len) || label || le64(data.len) || data`. -/
def encodeFramed (label data : List Nat) : List Nat :=
  [label.length] ++ label ++ [data.length] ++ data

private theorem append_eq_of_length_eq {α : Type} :
    ∀ {a₁ a₂ b₁ b₂ : List α}, a₁ ++ b₁ = a₂ ++ b₂ → a₁.length = a₂.length → a₁ = a₂ ∧ b₁ = b₂
  | [], [], _, _, h, _ => ⟨rfl, h⟩
  | _ :: _, [], _, _, _, hl => by simp at hl
  | [], _ :: _, _, _, _, hl => by simp at hl
  | x :: a₁, y :: a₂, b₁, b₂, h, hl => by
    simp only [List.cons_append, List.cons.injEq] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨ha, hb⟩ := append_eq_of_length_eq h.2 hl
    exact ⟨by rw [h.1, ha], hb⟩

/-- **Injectivity of framed XOF encoding (`encodeFramed_inj`)**:
two length-prefixed `(label, data)` frames with equal byte streams have identical `label` and `data`. -/
theorem encodeFramed_inj {l₁ d₁ l₂ d₂ : List Nat}
    (h : encodeFramed l₁ d₁ = encodeFramed l₂ d₂) : l₁ = l₂ ∧ d₁ = d₂ := by
  unfold encodeFramed at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hlenL, hrest⟩ := h
  rw [List.append_assoc, List.append_assoc] at hrest
  simp only [List.cons_append, List.nil_append] at hrest
  obtain ⟨hl, htail⟩ := append_eq_of_length_eq hrest hlenL
  simp only [List.cons.injEq] at htail
  exact ⟨hl, htail.2⟩

/-- Two distinct framed queries among `qs`, a list of `(label, data)`, with one digest. Some two
queries always collide, by counting; `qs` are the queries that were made. -/
structure FramedXofCollision {D : Type} (Xof : List Nat → D) (qs : List (List Nat × List Nat)) where
  label₁ : List Nat
  data₁ : List Nat
  label₂ : List Nat
  data₂ : List Nat
  mem₁ : (label₁, data₁) ∈ qs
  mem₂ : (label₂, data₂) ∈ qs
  hne : (label₁, data₁) ≠ (label₂, data₂)
  heq : Xof (encodeFramed label₁ data₁) = Xof (encodeFramed label₂ data₂)

/-- **Constructive Framed-XOF Binding (`framed_xof_binding_or_collision`)**:
equal sponge outputs on two framed inputs mean identical `(label, data)`, or the two inputs are a
`FramedXofCollision` (no `Function.Injective Xof` assumed). -/
theorem framed_xof_binding_or_collision {D : Type} (Xof : List Nat → D)
    (l₁ d₁ l₂ d₂ : List Nat)
    (h : Xof (encodeFramed l₁ d₁) = Xof (encodeFramed l₂ d₂)) :
    (l₁ = l₂ ∧ d₁ = d₂) ∨ Nonempty (FramedXofCollision Xof [(l₁, d₁), (l₂, d₂)]) := by
  by_cases hpair : (l₁, d₁) = (l₂, d₂)
  · exact Or.inl ⟨(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩
  · exact Or.inr ⟨⟨l₁, d₁, l₂, d₂, by simp, by simp, hpair, h⟩⟩

/-- **Negative control (`unframed_concat_allows_boundary_ambiguity`)**:
without length-prefixed framing, distinct `(label, data)` pairs collide before even entering the sponge,
whereas `encodeFramed` separates them cleanly. -/
theorem unframed_concat_allows_boundary_ambiguity :
    let l₁ : List Nat := [1]
    let d₁ : List Nat := [2, 3]
    let l₂ : List Nat := [1, 2]
    let d₂ : List Nat := [3]
    (l₁, d₁) ≠ (l₂, d₂) ∧ l₁ ++ d₁ = l₂ ++ d₂ ∧ encodeFramed l₁ d₁ ≠ encodeFramed l₂ d₂ := by
  decide

end FramedXof

/-! ## The step's opening, tied to the verifier -/

section SheetpanOpening

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

/-- **`dsig-sheetpan` PoW + `binPcsVerifyAt` soundness (`sheetpan_binPcs_pow_opening_sound`)**:
`Row.OpeningSound` at the step: over the joint space of `N · 2^20` grinding words and the verifier's
coins, for at most `1024` step claims and any committed word whose list members (at most the
step's list bound, by the `CWYZ26` hypothesis) each fail some claim, with no Merkle/XOF collision,
the step verifier accepts on at most a `2^-184` fraction. -/
theorem sheetpan_binPcs_pow_opening_sound : sheetpanRow.OpeningSound :=
  BinPcsPlan.Row.openingSound_of_meets sheetpan_meets

/-! ### The rows the recursion opens

`sheetpanRow` is the old `SpineStep` opening (`build_step_pcs_params`), which no prover builds any
more. The recursion's keys verify children opened at these rows, built in `dsig-sheetpan`
`transition/wrap.rs` (`compact_params(27)`, `compact_params(28)`: a registration whose keys verify
one or two children; `wrap::params()`: the opening `gadgets::wrap_fiber` authenticates), with the
witness and least query count the accounting's search gives each shape (`Dsig.Cost.sizeRow`). The
Rust test `transition::wrap::tests::params_are_the_lean_recursion_rows` holds those parameters to
the lines pinned below. They stay at `classical128` with 48-byte digests: the keys' in-circuit
verifier lays out 48-byte digests and these query counts. -/

/-- `compact_params(27)`: rate `1/16`, folds `[6, 3, 3]`, `2^9` final coefficients, `22` grinding bits. -/
def compactRow27 : Row := ⟨27, .classical128, 4, [6, 3, 3], 9, 22, 270465, 3440, 116081, 87⟩
/-- `compact_params(28)`: rate `1/16`, folds `[6, 4, 3]`, `2^9` final coefficients, `22` grinding bits. -/
def compactRow28 : Row := ⟨28, .classical128, 4, [6, 4, 3], 9, 22, 270465, 3440, 116081, 87⟩
/-- `wrap::params()`: rate `1/8`, folds `[7, 4]`, `2^12` final coefficients, `20` grinding bits. -/
def wrapRow29 : Row := ⟨29, .classical128, 3, [7, 4], 12, 20, 374561, 5751, 348857, 116⟩

/-- The rows the recursion's keys verify children at. -/
def recursionRows : List Row := [compactRow27, compactRow28, wrapRow29]

/-- **Each recursion row meets `classical128` and misses it with one query fewer.** -/
theorem recursionRows_check : recursionRows.all (fun r => r.meets && r.tight) = true := by
  decide +kernel

/-- **The recursion rows' opening statement** (`Row.OpeningSound`, conditional as that statement
is on `CWYZ26_AffineBaseFoldSound` at the row's shape). -/
theorem recursionRows_opening (r : BinPcsPlan.Row) (hr : r ∈ recursionRows) : r.OpeningSound := by
  have h := List.all_eq_true.mp recursionRows_check r hr
  simp only [Bool.and_eq_true] at h
  exact BinPcsPlan.Row.openingSound_of_meets h.1

/--
info: binpcs n=27 target=c rate=4 folds=6,3,3 final=9 pow=22 theta=270465 m=3440 D=116081 q=87 k=29
binpcs n=28 target=c rate=4 folds=6,4,3 final=9 pow=22 theta=270465 m=3440 D=116081 q=87 k=30
binpcs n=29 target=c rate=3 folds=7,4 final=12 pow=20 theta=374561 m=5751 D=348857 q=116 k=30
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (recursionRows.map BinPcsPlan.Row.line))

/-- **Explicit `Q`-query union bound (`sheetpan_q_query_union_bound`)**:
over `Q_ro ≤ 2^64` RO queries across `H + 1` IVC heights, the single-step classical budget
`Q_ro · rbr + 4 Q_ro^2 / 2^384` is at most `2^-128`, and the `(H + 1)`-height union
`(H + 1) · Q_ro · rbr` at most `(H + 1) · 2^-128`. -/
theorem sheetpan_q_query_union_bound (H Q_ro : Nat) (hQ : Q_ro ≤ 2 ^ 64) :
    (⟨Q_ro, 1, Nat.one_pos⟩ : Frac) * sheetpanRow.rbr +
      ⟨4 * Q_ro ^ 2, 2 ^ 384, Nat.two_pow_pos 384⟩ ≤ Frac.twoNeg 128 ∧
    (⟨(H + 1) * Q_ro, 1, Nat.one_pos⟩ : Frac) * sheetpanRow.rbr ≤
      (⟨H + 1, 1, Nat.one_pos⟩ : Frac) * Frac.twoNeg 128 := by
  constructor
  · have h1 : (⟨Q_ro, 1, Nat.one_pos⟩ : Frac) * sheetpanRow.rbr ≤
        (⟨2 ^ 64, 1, Nat.one_pos⟩ : Frac) * sheetpanRow.rbr := by
      have : (⟨Q_ro, 1, Nat.one_pos⟩ : Frac) ≤ ⟨2 ^ 64, 1, Nat.one_pos⟩ := by
        rw [Frac.le_def]; exact Nat.mul_le_mul_right 1 hQ
      exact frac_mul_le_mul this (Frac.le_refl _)
    have h2 : (⟨4 * Q_ro ^ 2, 2 ^ 384, Nat.two_pow_pos 384⟩ : Frac) ≤
        ⟨4 * (2 ^ 64) ^ 2, 2 ^ 384, Nat.two_pow_pos 384⟩ := by
      rw [Frac.le_def]
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_left hQ 2
    exact Frac.le_trans (Frac.add_le_add h1 h2) sheetpan_classical128_pow_sound
  · have hrbr := sheetpan_rbr_error_le_192
    generalize sheetpanRow.rbr = e at hrbr ⊢
    obtain ⟨en, ed, hed⟩ := e
    rw [Frac.le_def] at hrbr ⊢
    change en * 2 ^ 192 ≤ 1 * ed at hrbr
    rw [Nat.one_mul] at hrbr
    change ((H + 1) * Q_ro * en) * (1 * 2 ^ 128) ≤ ((H + 1) * 1) * (1 * ed)
    have h192 : en * (2 ^ 64 * 2 ^ 128) ≤ ed := by
      rw [← Nat.pow_add]
      exact hrbr
    have h192' : 2 ^ 64 * en * 2 ^ 128 ≤ ed := by
      have heq : 2 ^ 64 * en * 2 ^ 128 = en * (2 ^ 64 * 2 ^ 128) := by ac_rfl
      rw [heq]; exact h192
    have hq : Q_ro * en * 2 ^ 128 ≤ 2 ^ 64 * en * 2 ^ 128 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQ)
    have hstep : Q_ro * en * 2 ^ 128 ≤ ed := Nat.le_trans hq h192'
    have hmul := Nat.mul_le_mul_left (H + 1) hstep
    have hlhs : ((H + 1) * Q_ro * en) * (1 * 2 ^ 128) = (H + 1) * (Q_ro * en * 2 ^ 128) := by
      rw [Nat.one_mul]; ac_rfl
    have hrhs : ((H + 1) * 1) * (1 * ed) = (H + 1) * ed := by
      rw [Nat.one_mul, Nat.mul_one]
    rw [hlhs, hrhs]
    exact hmul

end SheetpanOpening

/--
info: [IACR-AUDIT PASS] Dsig.Spine.sheetpan_meets | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.sheetpan_queries_116_minimal | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.sheetpan_pow_required_for_q116 | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.sheetpan_rbr_error_le_192 | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.sheetpan_classical128_pow_sound | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.encodeFramed_inj | axioms: std | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Spine.encodeFramed]
[IACR-AUDIT PASS] Dsig.Spine.framed_xof_binding_or_collision | axioms: std | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Spine.encodeFramed, param:Xof]
[IACR-AUDIT PASS] Dsig.Spine.unframed_concat_allows_boundary_ambiguity | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.sheetpan_binPcs_pow_opening_sound | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.sheetpan_q_query_union_bound | axioms: std | vacuity: clean | prop_hyps: 1 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.recursionRows_check | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.recursionRows_opening | axioms: std | vacuity: clean | prop_hyps: 1 | pred_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  sheetpan_meets,
  sheetpan_queries_116_minimal,
  sheetpan_pow_required_for_q116,
  sheetpan_rbr_error_le_192,
  sheetpan_classical128_pow_sound,
  encodeFramed_inj,
  framed_xof_binding_or_collision,
  unframed_concat_allows_boundary_ambiguity,
  sheetpan_binPcs_pow_opening_sound,
  sheetpan_q_query_union_bound,
  recursionRows_check,
  recursionRows_opening
]

end Dsig.Spine
