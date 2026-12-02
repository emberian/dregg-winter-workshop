import Dsig.Emit.MlDsa65Sound
import Dsig.Emit.MlDsa.KeccakFSound
import Dsig.Emit.MlDsa.ResidueCoeff
import Dsig.Tactics

/-! # `Dsig.Emit.MlDsa65ResidueSound` — End-to-End Soundness of `mldsa65_residue`

Completes the promise of `Dsig.Emit.MlDsa.Parts` for the shipped `mldsa65_residue.dsig.cbor`
descriptor (`mlDsa65ResidueDescriptor`):

1. **Part embeddings (`sharedPart_sub_residue`, `keccakPart_sub_residue`)**: proves that both
   `mlDsa65SharedPart` (`DS`, hint/sponge/SampleInBall tables) and `mlDsa65KeccakPart` (`DK`,
   inline 24-round Keccak-f[1600] tables) embed into `mlDsa65ResidueDescriptor` via
   `SubDescriptor.of_names`, giving `Sat DS pub wit` and `KeccakPermutationRelation pub wit`
   directly from `Sat mlDsa65ResidueDescriptor pub wit` with zero unproved Keccak axioms.
2. **Range & norm gates (`zRes_bounds`, `zNormOk_of_sat`, `kRow_bounds`, `wRow_bounds`, `cRes_spec`)**:
   proves from `zResGates` (`zb`, `zc` booleanity + `g_z_range`), `hrGates` (`kb` booleanity),
   `h_row` (`DS`), and `sb_last` (`DS`) that:
   * `|zResOf pub wit s j| ≤ gamma1 - beta - 1 < gamma1 - beta` (`zNormOk (zResOf pub wit) = true`),
   * `|kRow pub wit t| ≤ 2^31`,
   * `0 ≤ wRow pub wit t < q`,
   * `cRes pub wit x ∈ {-1, 0, 1}` is congruent mod `q` to `(sibSeq pub wit tau).getD x 0`.
3. **Residue lifting (`wRow_eq_wApprox_of_satEval`)**: combines `residue_lo` and `residue_hi`
   (`ResidueCoeff.lean`) with `residue_P_bound`, `residueP_above`, `residue_lift`, and
   `wApprox_of_residue` (`Residue.lean`) to prove that every live row `256 r + j` of `h` holds
   `(wApprox aHat t1 (sibSeq pub wit tau) (zResOf pub wit) r).getD j 0`.
4. **End-to-end FIPS 204 Algorithm 8 soundness (`mlDsa65Residue_sound_witness`, `mlDsa65Residue_sound`)**:
   composes with `verify_of_rows` (`MlDsa65Sound.lean`) to prove
   `SatEval mlDsa65ResidueDescriptor pub wit → verifyDecoded 2 aHat t1 mu (ctildeOf pub wit) (zResOf pub wit) (hintOf pub wit) = true`.
-/

namespace Dsig.Emit.MlDsa

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

/-! ## 1. `SubDescriptor` instances for `mlDsa65ResidueDescriptor` -/

/-- `DS` (`mlDsa65SharedPart`) is a part of `mlDsa65ResidueDescriptor`. -/
theorem sharedPart_sub_residue : SubDescriptor DS mlDsa65ResidueDescriptor :=
  SubDescriptor.of_names sharedNames
    (fun s hs => by
      simp only [sharedNames, List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun g hg => by
      simp only [DS, mlDsa65SharedPart, List.mem_append] at hg
      show g ∈ zResGates ++ hGates ++ hrGates ++ kGates ++ stGates ++ spGates ++ sbGates ++ kfGates
      simp only [List.mem_append]
      rcases hg with (((h | h) | h) | h) | h <;> simp only [h, true_or, or_true])
    sharedPart_gate_tables
    (fun _ hp => hp)
    sharedPart_pull_tables
    (fun _ hb => by cases hb)
    rfl rfl

theorem sharedPart_of_residue {pub wit : TableAssignment}
    (h : Sat mlDsa65ResidueDescriptor pub wit) : Sat DS pub wit :=
  sharedPart_sub_residue.sat h

/-- `DK` (`mlDsa65KeccakPart`) is a part of `mlDsa65ResidueDescriptor`. -/
theorem keccakPart_sub_residue : SubDescriptor DK mlDsa65ResidueDescriptor :=
  SubDescriptor.of_names keccakNames
    (fun s hs => by
      simp only [keccakNames, List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun _ hg => List.mem_append_right _ hg)
    keccakPart_gate_tables
    (fun _ hp => by cases hp)
    rfl
    (fun _ hb => hb)
    keccakPart_bus_tables
    rfl

theorem keccakPart_of_residue {pub wit : TableAssignment}
    (h : Sat mlDsa65ResidueDescriptor pub wit) : Sat DK pub wit :=
  keccakPart_sub_residue.sat h

/-! ## 2. Public-column contract of `mldsa65_residue` (`pa`, `pt`, `kin.mub`) -/

/-- The public `pa` column holds `A[r][s][i] < q` on row `256 (5 r + s) + i`, where `A[r][s]` is
    the coefficient form of `aHat[r][s]` (`NTT(A[r][s]) ≡ aHat[r][s] (mod q)`), matching
    `crates/dsig-realcrypto/src/mldsa65_residue_circuit.rs::public_tables`. -/
def PublicAResidue (pub : TableAssignment) (aHat : Nat → Nat → Nat → Nat)
    (A : Nat → Nat → Nat → Nat) : Prop :=
  ∀ r s i, r < kRows → s < lCols → i < 256 →
    A r s i < q ∧
    pub "pa" "a" (256 * (5 * r + s) + i) = Fp61.ofNat (A r s i) ∧
    (ntt (tab (A r s))).getD i 0 % q = aHat r s i % q

/-- The public `pt` column holds `t1[r][i] < 2^10` on row `256 r + i`, matching
    `crates/dsig-realcrypto/src/mldsa65_residue_circuit.rs::public_tables`. -/
def PublicT1Residue (pub : TableAssignment) (t1 : Nat → Nat → Nat) : Prop :=
  ∀ r i, r < kRows → i < 256 →
    t1 r i < 2 ^ 10 ∧
    pub "pt" "t" (256 * r + i) = Fp61.ofNat (t1 r i)

/-! ## 3. Table gates and bounds on `z`, `hr`, `pa`, `pt`, `h`, `sb` -/

private theorem find_zRes : DR.tables.find? (fun t => t.name == "z") = some zResTable := rfl
private theorem find_hrRes : DR.tables.find? (fun t => t.name == "hr") = some hrTable := rfl
private theorem find_paRes : DR.tables.find? (fun t => t.name == "pa") = some paTable := rfl
private theorem find_ptRes : DR.tables.find? (fun t => t.name == "pt") = some ptTable := rfl

private theorem find_zRes_live : zResTable.columns.find? (fun x => x.name == "live") =
    some (.preprocessedValues "live" ((List.range 2048).map fun t => b2n (t < zResLive))) := rfl

private theorem zRes_gate {pub wit : TableAssignment} (h : Sat DR pub wit) {g : EmitPolyGate}
    (hg : g ∈ zResGates) (ht : g.table = "z") (t : Nat) (htl : t < 2048) :
    IntReflect.evalZ (rowZ (d := DR) pub wit zResTable t) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (t := zResTable) (by rw [ht]; exact find_zRes)
    (h.1 g (by
      show g ∈ zResGates ++ hGates ++ hrGates ++ kGates ++ stGates ++ spGates ++ sbGates ++ kfGates
      simp only [List.mem_append, hg, true_or]))
    t htl

private theorem zRes_bit {pub wit : TableAssignment} (h : Sat DR pub wit) {col : String}
    (hc : col ∈ zbBits ++ zcBits) (t : Nat) (htl : t < 2048) :
    rowZ (d := DR) pub wit zResTable t col = 0 ∨ rowZ (d := DR) pub wit zResTable t col = 1 := by
  have hg : mkBoolGate s!"zb_{col}" "z" col ∈ zResGates :=
    List.mem_append_left _ (List.mem_map.mpr ⟨col, hc, rfl⟩)
  exact bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) (zRes_gate h hg rfl t htl)

private theorem hr_gate {pub wit : TableAssignment} (h : Sat DR pub wit) {g : EmitPolyGate}
    (hg : g ∈ hrGates) (ht : g.table = "hr") (t : Nat) (htl : t < 2048) :
    IntReflect.evalZ (rowZ (d := DR) pub wit hrTable t) g.expr % (p61 : Int) = 0 :=
  polyGate_rowZ (t := hrTable) (by rw [ht]; exact find_hrRes)
    (h.1 g (by
      show g ∈ zResGates ++ hGates ++ hrGates ++ kGates ++ stGates ++ spGates ++ sbGates ++ kfGates
      simp only [List.mem_append, hg, true_or, or_true]))
    t htl

private theorem hr_bit {pub wit : TableAssignment} (h : Sat DR pub wit) {col : String}
    (hc : col ∈ kResBits) (t : Nat) (htl : t < 2048) :
    rowZ (d := DR) pub wit hrTable t col = 0 ∨ rowZ (d := DR) pub wit hrTable t col = 1 := by
  have hg : mkBoolGate s!"hrb_{col}" "hr" col ∈ hrGates :=
    List.mem_map.mpr ⟨col, hc, rfl⟩
  exact bit_of_bool (rowZ_nonneg _ _ _ _ _) (rowZ_lt _ _ _ _ _) (hr_gate h hg rfl t htl)

/-- **`z_range` bound.** Every live row `(s, j)` of `z` satisfies `|zResOf pub wit s j| ≤ gamma1 - beta - 1`,
    giving both `zNormOk (zResOf pub wit) = true` and `(zResOf pub wit s j).natAbs < 2^19`. -/
theorem zRes_bounds {pub wit : TableAssignment} (h : Sat DR pub wit) (s j : Nat)
    (hs : s < lCols) (hj : j < 256) :
    -((gamma1 - beta : Nat) : Int) < zResOf pub wit s j ∧
    zResOf pub wit s j < ((gamma1 - beta : Nat) : Int) ∧
    (zResOf pub wit s j).natAbs < 2 ^ 19 := by
  have htLive : 256 * s + j < zResLive := by unfold zResLive lCols at *; omega
  have ht2048 : 256 * s + j < 2048 := by unfold zResLive lCols at *; omega
  have hzb := packL_bounds (rowZ (d := DR) pub wit zResTable (256 * s + j)) zbBits fun col hc =>
    zRes_bit h (List.mem_append_left _ hc) (256 * s + j) ht2048
  have hzc := packL_bounds (rowZ (d := DR) pub wit zResTable (256 * s + j)) zcBits fun col hc =>
    zRes_bit h (List.mem_append_right _ hc) (256 * s + j) ht2048
  rw [show zbBits.length = 20 by decide] at hzb
  rw [show zcBits.length = 20 by decide] at hzc
  have hg := zRes_gate h (g := g_z_range) (List.mem_append_right _ List.mem_cons_self) rfl
    (256 * s + j) ht2048
  have hlive : rowZ (d := DR) pub wit zResTable (256 * s + j) "live" = 1 := by
    rw [rowZ_pre find_zRes_live (256 * s + j) ht2048 (b2n_lt _)]
    simp [b2n, htLive]
  simp only [g_z_range, gate, c, k, IntReflect.evalZ, evalZAdd, evalZMul, hlive, Int.one_mul, Int.mul_one,
    Int.add_zero] at hg
  have heq := gate_zero hg (by unfold zTop; omega)
  unfold zResOf zOff zTop gamma1 beta at *
  omega

theorem zNormOk_of_sat {pub wit : TableAssignment} (h : Sat DR pub wit) :
    zNormOk (zResOf pub wit) = true := by
  unfold zNormOk
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro s hs j hj
  obtain ⟨hlo, hhi, _⟩ := zRes_bounds h s j hs hj
  exact ⟨hlo, hhi⟩

/-- **`hr` 32-bit quotient bound:** `|kRow pub wit t| ≤ 2^31` for every live row `t < 1536`. -/
theorem kRow_bounds {pub wit : TableAssignment} (h : Sat DR pub wit) (t : Nat) (ht : t < hLive) :
    (kRow pub wit t).natAbs ≤ 2 ^ 31 := by
  have ht2048 : t < 2048 := by unfold hLive at ht; omega
  have hkb := packL_bounds (rowZ (d := DR) pub wit hrTable t) kResBits fun col hc =>
    hr_bit h hc t ht2048
  rw [show kResBits.length = 32 by decide] at hkb
  unfold kRow kOff
  omega

/-- **`h` canonical range bound:** `0 ≤ wRow pub wit t < q` for every live row `t < 1536`. -/
theorem wRow_bounds {pub wit : TableAssignment} (h : Sat DR pub wit) (t : Nat) (ht : t < hLive) :
    0 ≤ wRow pub wit t ∧ wRow pub wit t < (q : Int) := by
  have hDS := sharedPart_of_residue h
  have htl : t < 2048 := by unfold hLive at ht; omega
  have hp := h_pack hDS (cs := wbBits) (by decide) t htl
  have hwb := (h_row hDS t ht).wb_lt
  change 0 ≤ IntReflect.evalZ (he pub wit t) (packL wbBits) ∧
    IntReflect.evalZ (he pub wit t) (packL wbBits) < (q : Int)
  unfold q at *
  omega

/-- **`sb` last-block challenge spec:** `|cRes pub wit x| ≤ 1` and `sibSeq pub wit tau[x] ≡ cRes pub wit x (mod q)`. -/
theorem cRes_spec {pub wit : TableAssignment} (h : Sat DR pub wit) (x : Nat) (hx : x < 256) :
    (cRes pub wit x).natAbs ≤ 1 ∧
    CongQ (((sibSeq pub wit tau).getD x 0 : Nat) : Int) (cRes pub wit x) := by
  have hDS := sharedPart_of_residue h
  obtain ⟨hpl, hmi⟩ := sb_last hDS x hx
  have hvals := sibSeq_vals pub wit tau x
  change (rowZ (d := DS) pub wit sbTable (256 * 48 + x) "pl" -
      rowZ (d := DS) pub wit sbTable (256 * 48 + x) "mi").natAbs ≤ 1 ∧
    CongQ (((sibSeq pub wit tau).getD x 0 : Nat) : Int)
      (rowZ (d := DS) pub wit sbTable (256 * 48 + x) "pl" -
       rowZ (d := DS) pub wit sbTable (256 * 48 + x) "mi")
  rw [hpl, hmi]
  rcases hvals with hv | hv | hv <;> rw [hv]
  · refine ⟨by decide, ⟨0, by simp [encP, encM, q]⟩⟩
  · refine ⟨by decide, ⟨0, by simp [encP, encM, q]⟩⟩
  · refine ⟨by decide, ⟨1, by simp [encP, encM, q]⟩⟩

private theorem paA_eq_public {pub wit : TableAssignment} {aHat A : Nat → Nat → Nat → Nat}
    (hA : PublicAResidue pub aHat A) (r s i : Nat) (hr : r < kRows) (hs : s < lCols) (hi : i < 256) :
    paA pub wit r s i = (A r s i : Int) := by
  obtain ⟨hlt, hpub, _⟩ := hA r s i hr hs hi
  unfold paA rowZ evalEmitColAt
  have hf : paTable.columns.find? (fun x => x.name == "a") = some (.pubCol "a") := rfl
  rw [hf]
  change ((pub "pa" "a" (256 * (5 * r + s) + i)).val : Int) = (A r s i : Int)
  rw [hpub]
  simp only [Fp61.ofNat]
  rw [Nat.mod_eq_of_lt (by unfold q p61 at *; omega)]

private theorem ptT_eq_public {pub wit : TableAssignment} {t1 : Nat → Nat → Nat}
    (hT : PublicT1Residue pub t1) (r i : Nat) (hr : r < kRows) (hi : i < 256) :
    ptT pub wit r i = (t1 r i : Int) := by
  obtain ⟨hlt, hpub⟩ := hT r i hr hi
  unfold ptT rowZ evalEmitColAt
  have hf : ptTable.columns.find? (fun x => x.name == "t") = some (.pubCol "t") := rfl
  rw [hf]
  change ((pub "pt" "t" (256 * r + i)).val : Int) = (t1 r i : Int)
  rw [hpub]
  simp only [Fp61.ofNat]
  rw [Nat.mod_eq_of_lt (by unfold p61; omega)]

private theorem resP_eq_public {pub wit : TableAssignment} {aHat A : Nat → Nat → Nat → Nat}
    {t1 : Nat → Nat → Nat} (hA : PublicAResidue pub aHat A) (hT1 : PublicT1Residue pub t1)
    (r : Nat) (hr : r < kRows) (n : Nat) :
    resP pub wit r n =
      residueP (fun s i => (A r s i : Int)) (zResOf pub wit) (fun i => (t1 r i : Int)) (cRes pub wit) n := by
  unfold resP residueP
  have h1 :
      (sumZ lCols fun s => mulZ (paA pub wit r s) (zResOf pub wit s) n) =
      (sumZ lCols fun s => mulZ (fun i => (A r s i : Int)) (zResOf pub wit s) n) := by
    apply sumZ_ext
    intro s hs
    unfold mulZ
    apply sumZ_ext; intro i hi
    apply sumZ_ext; intro m _
    split
    · rw [paA_eq_public hA r s i hr hs hi]
    · rfl
  have h2 :
      mulZ (ptT pub wit r) (cRes pub wit) n =
      mulZ (fun i => (t1 r i : Int)) (cRes pub wit) n := by
    unfold mulZ
    apply sumZ_ext; intro i hi
    apply sumZ_ext; intro m _
    split
    · rw [ptT_eq_public hT1 r i hr hi]
    · rfl
  rw [h1, h2]

/-! ## 4. Lifting the `residue` eval check to `wApprox` and `verifyDecoded 2` -/

/-- **Every live row of `h` holds `wApprox` under `SatEval mlDsa65ResidueDescriptor`.** -/
theorem wRow_eq_wApprox_of_satEval {pub wit : TableAssignment}
    (hsat : SatEval mlDsa65ResidueDescriptor pub wit)
    (aHat A : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat)
    (hA : PublicAResidue pub aHat A) (hT1 : PublicT1Residue pub t1)
    (r j : Nat) (hr : r < kRows) (hj : j < 256) :
    (IntReflect.evalZ (he pub wit (256 * r + j)) (packL wbBits)).toNat =
      (wApprox aHat t1 (sibSeq pub wit tau) (zResOf pub wit) r).getD j 0 := by
  have hev : evalCheckSat DR pub wit residueCheck :=
    hsat.2 residueCheck List.mem_cons_self
  have hPbound : ∀ n, (resP pub wit r n).natAbs ≤ 2 ^ 54 := fun n => by
    rw [resP_eq_public hA hT1 r hr n]
    exact residue_P_bound (fun s i => (A r s i : Int)) (zResOf pub wit) (fun i => (t1 r i : Int))
      (cRes pub wit)
      (fun s i hs hi => by simpa using (hA r s i hr hs hi).1)
      (fun s i hs hi => (zRes_bounds hsat.1 s i hs hi).2.2)
      (fun i hi => by simpa using (hT1 r i hr hi).1)
      (fun i hi => (cRes_spec hsat.1 i hi).1) n
  have hP511 : resP pub wit r 511 = 0 := residueP_above _ _ _ _ 511 (Nat.le_refl _)
  have hW : ∀ i, i < 256 → 0 ≤ wRow pub wit (256 * r + i) ∧ wRow pub wit (256 * r + i) < (q : Int) :=
    fun i hi => wRow_bounds hsat.1 (256 * r + i) (by unfold hLive kRows at *; omega)
  have hK : ∀ i, i < 256 → (kRow pub wit (256 * r + i)).natAbs ≤ 2 ^ 31 :=
    fun i hi => kRow_bounds hsat.1 (256 * r + i) (by unfold hLive kRows at *; omega)
  have hlift := residue_lift (resP pub wit r) (fun i => wRow pub wit (256 * r + i))
    (fun i => kRow pub wit (256 * r + i)) (fun i => hqRow pub wit (256 * r + i))
    hPbound hP511 hW hK
    (fun i hi => residue_lo hev r i hr hi)
    (fun i hi => residue_hi hev r i hr hi) j hj
  rw [resP_eq_public hA hT1 r hr j, resP_eq_public hA hT1 r hr (j + 256)] at hlift
  have hwAp := wApprox_of_residue aHat t1 (sibSeq pub wit tau) (zResOf pub wit) r (A r)
    (cRes pub wit) (fun s hs i hi => (hA r s i hr hs hi).2.2)
    (fun i hi => (cRes_spec hsat.1 i hi).2) j hj
  have hEqInt : IntReflect.evalZ (he pub wit (256 * r + j)) (packL wbBits) =
      ((wApprox aHat t1 (sibSeq pub wit tau) (zResOf pub wit) r).getD j 0 : Int) := by
    have hrow : rowZ (d := DR) pub wit hTable (256 * r + j) = he pub wit (256 * r + j) :=
      funext fun col => rowZ_desc (d := DR) (d' := DS) pub wit hTable (256 * r + j) col
    have h1 := hlift.trans hwAp
    unfold wRow at h1
    rwa [hrow] at h1
  have hToNat := congrArg Int.toNat hEqInt
  simpa only [Int.toNat_natCast] using hToNat

/-- **End-to-end soundness of the shipped `mldsa65_residue` descriptor (with extracted signature).**
    A satisfying `SatEval` assignment of `mlDsa65ResidueDescriptor` whose public columns `pa`, `pt`,
    and `kin.mub` hold `A = NTT⁻¹(aHat)`, `t1`, and `mu` carries a signature
    `(ctildeOf pub wit, zResOf pub wit, hintOf pub wit)` that FIPS 204 Algorithm 8
    (`verifyDecoded 2`, SampleInBall from the first two SHAKE256 blocks) accepts, with zero
    unproved Keccak hypotheses. -/
theorem mlDsa65Residue_sound_witness {pub wit : TableAssignment}
    (hsat : SatEval mlDsa65ResidueDescriptor pub wit)
    (aHat A : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (mu : List UInt8)
    (hA : PublicAResidue pub aHat A) (hT : PublicT1Residue pub t1) (hmu : PublicMu pub mu) :
    verifyDecoded 2 aHat t1 mu (ctildeOf pub wit) (zResOf pub wit) (hintOf pub wit) = true :=
  verify_of_rows (sharedPart_of_residue hsat.1) aHat t1 mu (zResOf pub wit)
    (KF.keccakPermutationRelation_of_sat (keccakPart_of_residue hsat.1)) hmu
    (zNormOk_of_sat hsat.1)
    (fun r j hr hj => wRow_eq_wApprox_of_satEval hsat aHat A t1 hA hT r j hr hj)

/-- Existential corollary of `mlDsa65Residue_sound_witness`. -/
theorem mlDsa65Residue_sound {pub wit : TableAssignment}
    (hsat : SatEval mlDsa65ResidueDescriptor pub wit)
    (aHat A : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (mu : List UInt8)
    (hA : PublicAResidue pub aHat A) (hT : PublicT1Residue pub t1) (hmu : PublicMu pub mu) :
    ∃ (ctilde : List UInt8) (z : Nat → Nat → Int) (h : Nat → Nat → Bool),
      verifyDecoded 2 aHat t1 mu ctilde z h = true :=
  ⟨ctildeOf pub wit, zResOf pub wit, hintOf pub wit,
    mlDsa65Residue_sound_witness hsat aHat A t1 mu hA hT hmu⟩

/-- **Falsifier for `g_z_range`:** an out-of-norm `z` coefficient (`zResOf pub wit 0 0 = gamma1 - beta`,
    one above the FIPS 204 `‖z‖_∞ < gamma1 - beta` limit) is unconditionally rejected by
    `SatEval mlDsa65ResidueDescriptor`. -/
theorem mlDsa65Residue_out_of_norm_z_rejected {pub wit : TableAssignment}
    (hz : zResOf pub wit 0 0 = ((gamma1 - beta : Nat) : Int)) :
    ¬ SatEval mlDsa65ResidueDescriptor pub wit := by
  intro hsat
  have hb := (zRes_bounds hsat.1 0 0 (by decide) (by decide)).2.1
  omega

/-- info: [IACR-AUDIT PASS] Dsig.Emit.MlDsa.sharedPart_sub_residue | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.keccakPart_sub_residue | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.zRes_bounds | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.zNormOk_of_sat | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.kRow_bounds | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.wRow_bounds | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.cRes_spec | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.Ir.Sat]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.wRow_eq_wApprox_of_satEval | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 5 | pred_hyps: [Dsig.Emit.MlDsa.PublicAResidue, Dsig.Emit.MlDsa.PublicT1Residue, Dsig.Ir.SatEval]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.mlDsa65Residue_sound_witness | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 4 | pred_hyps: [Dsig.Emit.MlDsa.PublicAResidue, Dsig.Emit.MlDsa.PublicMu, Dsig.Emit.MlDsa.PublicT1Residue, Dsig.Ir.SatEval]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.mlDsa65Residue_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 4 | pred_hyps: [Dsig.Emit.MlDsa.PublicAResidue, Dsig.Emit.MlDsa.PublicMu, Dsig.Emit.MlDsa.PublicT1Residue, Dsig.Ir.SatEval]
[IACR-AUDIT PASS] Dsig.Emit.MlDsa.mlDsa65Residue_out_of_norm_z_rejected | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Emit.MlDsa.zResOf] -/
#guard_msgs in
#audit_iacr_theorems [
  sharedPart_sub_residue,
  keccakPart_sub_residue,
  zRes_bounds,
  zNormOk_of_sat,
  kRow_bounds,
  wRow_bounds,
  cRes_spec,
  wRow_eq_wApprox_of_satEval,
  mlDsa65Residue_sound_witness,
  mlDsa65Residue_sound,
  mlDsa65Residue_out_of_norm_z_rejected
]

end Dsig.Emit.MlDsa
