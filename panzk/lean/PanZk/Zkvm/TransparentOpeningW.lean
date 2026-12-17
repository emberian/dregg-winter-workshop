import PanZk.Zkvm.TransparentOpeningSig

/-! # The opening's field half: the ring-switching weight `W` from its regions' runs

`BinPcsVerify.wEvalOf` of one claim of weight one is `frobEval` of the Frobenius coefficients
`c_i = tT (i mod 5) · sT (i mod 64)` (`BinPcsVerifyEval.cAt_eq`, `frobEval_eq`). Two regions check
the advice cell the sum-check's end reads as `W`: the Frobenius region (`SemVmQueryPhase.frobSrc`,
its body `frobProg`) computes the tables `sT α a`, `a < 64`, and `tT α b`, `b < 5`, from the coin
`alpha` and traps unless the advice tables hold them (`tri_frobProg`); the weight region
(`wSrc`) sums the 320 terms, eight per lane. -/

namespace PanZk.Zkvm.TransparentOpeningW

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpeningSound (extW advVal)
open Dsig.BinField (BinExt320 GF2_64 npow npow_add)
open Dsig.Piop (CommRingOps LawfulCommRing)
open PanZk.Zkvm.TransparentReplay (cellWord)
open PanZk.Zkvm.BinExtRecursion (frob)
open Dsig.Crypto.RingSwitchSubfield (ofLimb0 rsum)
open Dsig.Spine.BinPcsVerify (esum dualBasis dualYFrob sqIterG)
open Dsig.Spine.BinPcsVerifyEval (sT tT F32e Yp esum_foldl esum_map_range esum_flatMap_range
  esum_filterMap_range sqIterG_eq rsum_congr' rsum_mul')
open PanZk.Zkvm.TransparentOpeningField (tri_extAdd tri_addC tri_streamExt1 tri_pure_bind getD_mem mono_ext
  tri_valBad tri_orAll_all addC_grows valBad_grows)

set_option autoImplicit false

/-! ## Linear combinations as sums -/

/-- A linear combination is its constant plus the sum of its terms. -/
theorem linVal_esum (x : Nat → BinExt320) (c : BinExt320) (ts : List (Nat × Nat × BinExt320)) :
    linVal x c ts = CommRingOps.add c (esum (ts.map fun t => CommRingOps.mul t.2.2 (frob t.2.1 (x t.1)))) := by
  rw [← esum_foldl, List.foldl_map]
  rfl

theorem gfE_eq (c : GF2_64) : gfE c = ofLimb0 c := by
  apply Subtype.ext
  show [GF2_64.ofNat c.val, GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0] =
    [c, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero]
  have h : GF2_64.ofNat c.val = c := GF2_64.ext (Nat.mod_eq_of_lt c.isLt)
  rw [h]
  rfl

theorem y_eq : BinExt320.ofWords 0 1 0 0 0 = BinExt320.Y := by
  have h : BinExt320.ofWords 0 1 0 0 0 = Yp 1 :=
    Subtype.ext (by rw [Dsig.Spine.BinPcsVerifyEval.Yp_val.2.1]; rfl)
  rw [h]
  exact LawfulCommRing.mul_one _

/-- The program's table `sTab a`: `Σ_u d_u^(2^a) α^u`, as `sT`. -/
theorem sTab_val (x : Nat → BinExt320) (pows : List Nat) (α : BinExt320) (a : Nat)
    (hp : ∀ u < 64, x (pows.getD u 0) = npow α u) :
    linVal x 0 ((List.range 64).map fun u =>
      (pows.getD u 0, 0, gfE (sqIterG a (dualBasis.getD u (GF2_64.ofNat 0))))) = sT α a := by
  rw [linVal_esum, List.map_map, esum_map_range]
  show CommRingOps.add CommRingOps.zero _ = _
  rw [LawfulCommRing.zero_add]
  refine rsum_congr' 64 fun u hu => ?_
  show CommRingOps.mul (gfE _) (x (pows.getD u 0)) = _
  rw [hp u hu, gfE_eq, sqIterG_eq]
  rfl

/-- The program's table `tTab b`: `Σ_v Σ_{d ∈ mask_v} Y^d α^(64 v)`, as `tT`. -/
theorem tTab_val (x : Nat → BinExt320) (pow64 : List Nat) (α : BinExt320) (b : Nat)
    (hp : ∀ v < 5, x (pow64.getD v 0) = npow α (64 * v)) :
    linVal x 0 ((List.range 5).flatMap fun v => (List.range 5).filterMap fun d =>
      if ((dualYFrob b).getD v 0).testBit d then some (pow64.getD v 0, 0, BinExt320.ofWords 0 1 0 0 0 ^ d)
      else none) = tT α b := by
  rw [linVal_esum, List.map_flatMap, esum_flatMap_range]
  show CommRingOps.add CommRingOps.zero _ = _
  rw [LawfulCommRing.zero_add]
  refine rsum_congr' 5 fun v hv => ?_
  rw [List.map_filterMap]
  have e : ∀ d, Option.map (fun t : Nat × Nat × BinExt320 => CommRingOps.mul t.2.2 (frob t.2.1 (x t.1)))
      (if ((dualYFrob b).getD v 0).testBit d then some (pow64.getD v 0, 0, BinExt320.ofWords 0 1 0 0 0 ^ d)
        else none) =
      if ((dualYFrob b).getD v 0).testBit d then some (CommRingOps.mul (Yp d) (npow α (64 * v))) else none := by
    intro d
    split
    · show some (CommRingOps.mul (BinExt320.ofWords 0 1 0 0 0 ^ d) (x (pow64.getD v 0))) = _
      rw [hp v hv, y_eq]
      rfl
    · rfl
  simp only [e]
  rw [esum_filterMap_range, F32e, LawfulCommRing.mul_comm, ← rsum_mul']
  refine rsum_congr' 5 fun d _ => ?_
  split
  · exact LawfulCommRing.mul_comm _ _
  · exact (LawfulCommRing.mul_zero _).symm

#assert_std_axioms linVal_esum gfE_eq y_eq sTab_val tTab_val

/-! ## The Frobenius region -/

theorem npow_mulE (a : BinExt320) (m : Nat) : ∀ n, npow a (m * n) = npow (npow a m) n
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, npow_add, npow_mulE a m n, Dsig.BinField.npow_succ' (npow a m) n]

/-- `x_a^(2^f)` as one term. -/
theorem linVal_frob1 (x : Nat → BinExt320) (a f : Nat) :
    linVal x 0 [(a, f, (1 : BinExt320))] = npow (x a) (2 ^ f) := by
  show CommRingOps.add CommRingOps.zero (CommRingOps.mul CommRingOps.one (frob f (x a))) = _
  rw [LawfulCommRing.one_mul, LawfulCommRing.zero_add, PanZk.Zkvm.BinExtRecursion.frob_eq_npow]

/-- **Linear combinations over a list**: their values are `linVal` of their terms. -/
theorem tri_mapLin (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (c : BinExt320)
    (f : Nat → List (Nat × Nat × BinExt320)) (hops : ∀ n e, R n e → ∀ a, ∀ t ∈ f a, t.1 < e) :
    ∀ l : List Nat, Tri E R (l.mapM fun a => SP.extLinC c (f a))
      (fun xs n e => R n e ∧ xs.length = l.length ∧ (∀ y ∈ xs, y < e) ∧
        ∀ k (hk : k < l.length), E.x (xs.getD k 0) = linVal E.x c (f l[k]))
  | [] => tri_ret E [] fun _ _ h => ⟨h, rfl, fun _ hy => absurd hy List.not_mem_nil,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | a :: l => by
    rw [List.mapM_cons]
    refine tri_bind E (tri_extLinC E R c (f a)) fun x => ?_
    let R' : Nat → Nat → Prop := fun n e => R n e ∧ x < e ∧ E.x x = linVal E.x c (f a)
    have hR' : Mono R' := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hR n e n' e' hn he h1, by omega, h3⟩
    refine tri_bind E (tri_conseq E (tri_mapLin E R' hR' c f (fun n e h => hops n e h.1) l)
      (fun n e ⟨hRn, he, hx⟩ => ⟨hR n x n e (Nat.le_refl _) (by omega) hRn, by omega,
        hx fun t ht => hops n x hRn a t ht⟩) fun _ _ _ h => h) fun xs => ?_
    refine tri_ret E _ fun n e ⟨⟨hRn, hx, hxv⟩, hl, hxs, hk⟩ => ⟨hRn, by simp [hl], fun y hy => ?_, fun k hk' => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hxs y hy
    · cases k with
      | zero => exact hxv
      | succ k => exact hk k (by simp at hk'; omega)

/-- **`frobTabs`**: on the powers `α^u` (`u < 64`) and `α^(64 v)` (`v < 5`), the tables `sT α a`
and `tT α b`. -/
theorem tri_frobTabs (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (pows pow64 : List Nat) (α : BinExt320)
    (hops : ∀ n e, R n e → (∀ u < 64, pows.getD u 0 < e) ∧ ∀ v < 5, pow64.getD v 0 < e)
    (hp : ∀ n e, R n e → ∀ u < 64, E.x (pows.getD u 0) = npow α u)
    (hq : ∀ n e, R n e → ∀ v < 5, E.x (pow64.getD v 0) = npow α (64 * v)) :
    Tri E R (frobTabs pows pow64) (fun st n e => R n e ∧ st.1.length = 64 ∧ st.2.length = 5 ∧
      (∀ y ∈ st.1, y < e) ∧ (∀ y ∈ st.2, y < e) ∧ (∀ a < 64, E.x (st.1.getD a 0) = sT α a) ∧
      ∀ b < 5, E.x (st.2.getD b 0) = tT α b) := by
  unfold frobTabs
  dsimp only
  refine tri_bind E (tri_mapLin E R hR 0 _ (fun n e h a t ht => by
    simp only [List.mem_map, List.mem_range] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact (hops n e h).1 u hu) (List.range 64)) fun sTab => ?_
  let R2 : Nat → Nat → Prop := fun n e => R n e ∧ sTab.length = 64 ∧ (∀ y ∈ sTab, y < e) ∧
    ∀ a < 64, E.x (sTab.getD a 0) = sT α a
  have hR2 : Mono R2 := fun n e n' e' hn he ⟨h1, h2, h3, h4⟩ =>
    ⟨hR n e n' e' hn he h1, h2, fun y hy => by have := h3 y hy; omega, h4⟩
  refine tri_bind E (tri_conseq E (tri_mapLin E R2 hR2 0 _ (fun n e h b t ht => by
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at ht
    obtain ⟨v, hv, d, _, hd⟩ := ht
    split at hd
    · cases hd; exact (hops n e h.1).2 v hv
    · cases hd) (List.range 5))
    (fun n e ⟨hRn, hl, hs, hk⟩ => ⟨hRn, by simpa using hl, hs, fun a ha => by
      rw [hk a (by simpa using ha), List.getElem_range]; exact sTab_val E.x pows α a (hp n e hRn)⟩) fun _ _ _ h => h)
    fun tTab => ?_
  refine tri_ret E _ fun n e ⟨⟨hRn, hl1, hs1, hk1⟩, hl, hs, hk⟩ => ⟨hRn, hl1, by simpa using hl, hs1, hs, hk1,
    fun b hb => ?_⟩
  rw [hk b (by simpa using hb), List.getElem_range]
  exact tTab_val E.x pow64 α b (hq n e hRn)

#assert_std_axioms npow_mulE linVal_frob1 tri_mapLin tri_frobTabs

/-- The Frobenius region's program: `frobSrc`'s body (`frobSrc_eq`). -/
def frobProg (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let pFC ← SP.arg0
  let alpha ← streamExt one fd.alpha
  let oneE ← SP.extConst 1
  let mut pows : List Nat := [oneE, alpha]
  for _ in List.range 62 do
    let x ← SP.extMul (pows.getD (pows.length - 1) 0) alpha
    pows := pows ++ [x]
  let a64 ← SP.extLinC 0 [(pows.getD 32 0, 1, 1)]
  let a128 ← SP.extLinC 0 [(pows.getD 32 0, 2, 1)]
  let a192 ← SP.extMul a128 a64
  let a256 ← SP.extLinC 0 [(pows.getD 32 0, 3, 1)]
  let (sTab, tTab) ← frobTabs pows [oneE, a64, a128, a192, a256]
  let sb ← addC pFC la.sTab
  let mut bads : List Nat := []
  for a in List.range 64 do
    let c ← addC sb (3 * a)
    let bb ← valBad one c (sTab.getD a 0)
    bads := bads ++ [bb]
  let tb ← addC pFC la.tTab
  for j in List.range 12 do
    let c ← addC tb (3 * j)
    let bb ← valBad one c (tTab.getD (j % 5) 0)
    bads := bads ++ [bb]
  let bad ← orAll bads
  SP.trapIf (if ck.frob then bad else z)
  return one

theorem frobSrc_eq (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) :
    frobSrc rid fd la ck = SP.regionC rid "binpcs_frob" 1 0 (frobProg fd la ck) := rfl

/-- The Frobenius tables in the advice from the codeword cell `p`: cell `sTab + 3 a` holds `sT α a`
and cell `tTab + 3 j` holds `tT α (j mod 5)`. -/
def FrobAt (heap : BitVec 64 → BitVec 64 × BitVec 64) (p : BitVec 64) (la : AdvLay) (α : BinExt320) : Prop :=
  (∀ a < 64, advVal heap (p + BitVec.ofNat 64 la.sTab + BitVec.ofNat 64 (3 * a)) = sT α a) ∧
  ∀ j < 12, advVal heap (p + BitVec.ofNat 64 la.tTab + BitVec.ofNat 64 (3 * j)) = tT α (j % 5)

set_option maxHeartbeats 4000000 in
/-- **The Frobenius region** (`frobProg`), on the codeword cell `E.w 0`: `FrobAt` at the coin
`alpha`. -/
theorem tri_frobProg (E : Env) (fd : FdShape) (la : AdvLay) :
    Tri E (fun n _ => 2 ≤ n) (frobProg fd la {})
      (fun _ _ _ => FrobAt E.heap (E.w 0) la (extW (heapStream E.heap 0#64) fd.alpha)) := by
  let α := extW (heapStream E.heap 0#64) fd.alpha
  unfold frobProg
  refine tri_bind E (tri_const E _ 1#64) fun one => ?_
  let B : Nat → Nat → Prop := fun n _ => 2 ≤ n ∧ one < n ∧ E.w one = 1#64
  have hB : Mono B := fun _ _ _ _ h _ ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩
  refine tri_conseq E (P := B) ?_ (fun n e ⟨h2, hn, hw⟩ => ⟨by omega, by omega, hw⟩) fun _ _ _ h => h
  refine tri_seq E (SpGrows.grows_const _) hB fun z => ?_
  refine tri_pure_bind E ?_
  refine tri_bind E (tri_streamExt1 E B hB one fd.alpha fun n e h => ⟨h.2.1, h.2.2⟩) fun alpha => ?_
  refine tri_bind E (tri_extLinC E _ 1 []) fun oneE => ?_
  let B2 : Nat → Nat → Prop := fun n e => B n e ∧ alpha < e ∧ E.x alpha = α ∧ oneE < e ∧ E.x oneE = npow α 0
  have hB2 : Mono B2 := fun n e n' e' hn he ⟨h1, h2, h3, h4, h5⟩ => ⟨hB n e n' e' hn he h1, by omega, h3, by omega, h5⟩
  -- the powers `α^u`
  let I : Nat → List Nat → Nat → Nat → Prop := fun i pows n e => B2 n e ∧ pows.length = i + 2 ∧
    (∀ y ∈ pows, y < e) ∧ ∀ u < i + 2, E.x (pows.getD u 0) = npow α u
  have hI : ∀ i pows, Mono (I i pows) := fun i pows n e n' e' hn he ⟨h1, h2, h3, h4⟩ =>
    ⟨hB2 n e n' e' hn he h1, h2, fun y hy => by have := h3 y hy; omega, h4⟩
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range 62) _ I ?_ [oneE, alpha])
    (fun n e ⟨⟨hBn, ha, hax⟩, he, hx⟩ => ⟨⟨hBn, by omega, hax, by omega, hx fun t ht => absurd ht List.not_mem_nil⟩,
      rfl, fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> omega, fun u hu => by
      rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
      · rw [List.getD_cons_zero]; exact hx fun t ht => absurd ht List.not_mem_nil
      · show E.x alpha = npow α 1
        rw [hax]; exact (LawfulCommRing.mul_one α).symm⟩) fun _ _ _ h => h) fun pows => ?_
  · intro i hi pows
    simp only [List.length_range] at hi
    refine tri_bind E (tri_extMul E _ _ _) fun x => ?_
    refine tri_ret E _ fun n e ⟨⟨hB2', hl, hps, hv⟩, he, hx⟩ => ⟨_, rfl, ?_⟩
    have hlast : pows.getD (pows.length - 1) 0 < x := hps _ (getD_mem (by omega))
    refine ⟨hB2 n x n e (Nat.le_refl _) (by omega) hB2', by simp [hl], fun y hy => ?_, fun u hu => ?_⟩
    · rcases List.mem_append.mp hy with hy | hy
      · have := hps y hy; omega
      · rw [List.mem_singleton.mp hy]; omega
    · by_cases hu' : u < i + 2
      · rw [getD_append_lt _ _ _ _ (by omega)]; exact hv u hu'
      · have : u = i + 2 := by omega
        subst this
        rw [getD_append_ge _ _ _ _ (by omega), hl, Nat.sub_self]
        show E.x x = _
        rw [hx hlast (by have := hB2'.2.1; omega), hl, show i + 2 - 1 = i + 1 by omega, hv (i + 1) (by omega),
          hB2'.2.2.1]
        exact (Dsig.BinField.npow_succ' α (i + 1)).symm
  simp only [List.length_range]
  -- `α^64`, `α^128`, `α^192`, `α^256`
  let P0 : Nat → Nat → Prop := fun n e => I 62 pows n e
  have hP0 : Mono P0 := hI 62 pows
  have h32 : ∀ n e, P0 n e → pows.getD 32 0 < e ∧ E.x (pows.getD 32 0) = npow α 32 := fun n e h =>
    ⟨h.2.2.1 _ (getD_mem (by rw [h.2.1]; omega)), h.2.2.2 32 (by omega)⟩
  have hpow (f : Nat) : ∀ n a, P0 n a → (∀ t ∈ [(pows.getD 32 0, f, (1 : BinExt320))], t.1 < a) := fun n a h t ht => by
    rw [List.mem_singleton.mp ht]; exact (h32 n a h).1
  refine tri_bind E (tri_extLinC E P0 0 _) fun a64 => ?_
  refine tri_bind E (tri_extLinC E _ 0 _) fun a128 => ?_
  refine tri_bind E (tri_extMul E _ a128 a64) fun a192 => ?_
  refine tri_bind E (tri_extLinC E _ 0 _) fun a256 => ?_
  let P1 : Nat → Nat → Prop := fun n e => P0 n e ∧ a256 < e ∧ a64 < a128 ∧ a128 < a192 ∧ a192 < a256 ∧
    E.x a64 = npow α 64 ∧ E.x a128 = npow α 128 ∧ E.x a192 = npow α 192 ∧
    E.x a256 = npow α 256
  have hP1 : Mono P1 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hP0 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := P1) ?_ (fun n e ⟨⟨⟨⟨hP0', he1, h64⟩, he2, h128⟩, he3, h192⟩, he4, h256⟩ => ?_)
    fun _ _ _ h => h
  rotate_left
  · have hx64 := h64 (hpow 1 n a64 hP0')
    have hP0a := hP0 n a64 n a128 (Nat.le_refl _) (by omega) hP0'
    have hx128 := h128 (hpow 2 n a128 hP0a)
    have hP0b := hP0 n a128 n a192 (Nat.le_refl _) (by omega) hP0a
    have hP0c := hP0 n a192 n a256 (Nat.le_refl _) (by omega) hP0b
    have hx256 := h256 (hpow 3 n a256 hP0c)
    rw [linVal_frob1, (h32 n a64 hP0').2, ← npow_mulE] at hx64
    rw [linVal_frob1, (h32 n a64 hP0').2, ← npow_mulE] at hx128
    rw [linVal_frob1, (h32 n a64 hP0').2, ← npow_mulE] at hx256
    refine ⟨hP0 n a64 n e (Nat.le_refl _) (by omega) hP0', by omega, by omega, by omega, by omega,
      hx64, hx128, ?_, hx256⟩
    rw [h192 (by omega) (by omega), hx128, hx64]
    exact (npow_add α 128 64).symm
  -- the tables
  have hp64 : ∀ n e, P1 n e → ∀ v < 5, ([oneE, a64, a128, a192, a256] : List Nat).getD v 0 < e ∧
      E.x (([oneE, a64, a128, a192, a256] : List Nat).getD v 0) = npow α (64 * v) := fun n e h v hv => by
    obtain ⟨hP0', h1, h2, h3, h4, h5, h6, h7⟩ := h
    have ho := hP0'.1.2.2.2
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by show oneE < e; have := ho.1; omega, ho.2⟩
    · exact ⟨by show a64 < e; omega, h5⟩
    · exact ⟨by show a128 < e; omega, h6⟩
    · exact ⟨by show a192 < e; omega, h7.1⟩
    · exact ⟨h1, h7.2⟩
  refine tri_bind E (tri_frobTabs E P1 hP1 pows [oneE, a64, a128, a192, a256] α
    (fun n e h => ⟨fun u hu => h.1.2.2.1 _ (getD_mem (by rw [h.1.2.1]; omega)), fun v hv => (hp64 n e h v hv).1⟩)
    (fun n e h u hu => h.1.2.2.2 u (by omega)) (fun n e h v hv => (hp64 n e h v hv).2)) fun st => ?_
  obtain ⟨sTab, tTab⟩ := st
  dsimp only
  -- the checks against the advice tables
  let Q0 : Nat → Nat → Prop := fun n e => B n e ∧ (∀ y ∈ sTab, y < e) ∧ sTab.length = 64 ∧
    (∀ y ∈ tTab, y < e) ∧ tTab.length = 5 ∧ (∀ a < 64, E.x (sTab.getD a 0) = sT α a) ∧
    ∀ b < 5, E.x (tTab.getD b 0) = tT α b
  have hQ0 : Mono Q0 := fun n e n' e' hn he ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨hB n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega, h3, fun y hy => by have := h4 y hy; omega,
      h5, h6, h7⟩
  refine tri_conseq E (P := Q0) ?_ (fun n e ⟨hP1', hl1, hl2, hs1, hs2, hv1, hv2⟩ =>
    ⟨hP1'.1.1.1, hs1, hl1, hs2, hl2, hv1, hv2⟩) fun _ _ _ h => h
  have hone : ∀ n e, Q0 n e → (E.w one).getLsbD 0 = true := fun n e h => by rw [h.1.2.2]; rfl
  refine tri_bind E (tri_conseq E (tri_addC E Q0 hQ0 0 la.sTab) (fun n e h => ⟨h, by have := h.1.1; omega⟩)
    fun _ _ _ h => h) fun sb => ?_
  let SC (bads : List Nat) (a : Nat) : Prop := ∀ a' < a, (E.w (bads.getD a' 0)).getLsbD 0 = false →
    advVal E.heap (E.w 0 + BitVec.ofNat 64 la.sTab + BitVec.ofNat 64 (3 * a')) = sT α a'
  let L1 : Nat → List Nat → Nat → Nat → Prop := fun a bads n e =>
    ((Q0 n e ∧ sb < n ∧ E.w sb = E.w 0 + BitVec.ofNat 64 la.sTab) ∧ ∀ y ∈ bads, y < n) ∧ bads.length = a ∧
      SC bads a
  have hL1 : ∀ a bads, Mono (L1 a bads) := fun a bads n e n' e' hn he ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5, h6⟩ =>
    ⟨⟨⟨hQ0 n e n' e' hn he h1, by omega, h3⟩, fun y hy => by have := h4 y hy; omega⟩, h5, h6⟩
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range 64) _ L1 ?_ [])
    (fun n e h => ⟨⟨h, fun _ hy => absurd hy List.not_mem_nil⟩, rfl, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩)
    fun _ _ _ h => h) fun bads => ?_
  · intro a ha bads
    simp only [List.length_range] at ha
    simp only [List.getElem_range]
    have hI := hL1 a bads
    refine tri_bind E (tri_conseq E (tri_addC E _ hI sb (3 * a)) (fun n e h => ⟨h, h.1.1.2.1⟩)
      fun _ _ _ h => h) fun c => ?_
    let T : Nat → Nat → Prop := fun n e => L1 a bads n e ∧ c < n ∧ E.w c = E.w sb + BitVec.ofNat 64 (3 * a)
    have hT : Mono T := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hI n e n' e' hn he h1, by omega, h3⟩
    refine tri_bind E (tri_conseq E (tri_assume E ((E.w one).getLsbD 0 = true) (valBad_grows ..)
      fun hen => tri_valBad E T hT one c (sTab.getD a 0) hen)
      (fun n e h => ⟨hone n e h.1.1.1.1, h, h.1.1.1.1.1.2.1, h.2.1,
        h.1.1.1.1.2.1 _ (getD_mem (by rw [h.1.1.1.1.2.2.1]; exact ha))⟩) fun _ _ _ h => h) fun bb => ?_
    refine tri_ret E _ fun n e ⟨⟨⟨⟨hQ, hbs⟩, hl, hsc⟩, hc, hcw⟩, hb, hval⟩ => ⟨_, rfl, ⟨hQ, fun y hy => ?_⟩, by simp [hl],
      fun a' ha' hbit => ?_⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact hbs y hy
      · rw [List.mem_singleton.mp hy]; exact hb
    · by_cases h' : a' < a
      · rw [getD_append_lt _ _ _ _ (by omega)] at hbit
        exact hsc a' h' hbit
      · have : a' = a := by omega
        subst this
        rw [getD_append_ge _ _ _ _ (by omega), hl, Nat.sub_self] at hbit
        rw [← hQ.2.2, ← hcw, hval hbit, hQ.1.2.2.2.2.2.1 a' ha]
  simp only [List.length_range]
  refine tri_bind E (tri_conseq E (tri_addC E (L1 64 bads) (hL1 64 bads) 0 la.tTab)
    (fun n e h => ⟨h, by have := h.1.1.1.1.1; omega⟩) fun _ _ _ h => h) fun tb => ?_
  let TC (bads : List Nat) (j : Nat) : Prop := ∀ j' < j, (E.w (bads.getD (64 + j') 0)).getLsbD 0 = false →
    advVal E.heap (E.w 0 + BitVec.ofNat 64 la.tTab + BitVec.ofNat 64 (3 * j')) = tT α (j' % 5)
  let L2 : Nat → List Nat → Nat → Nat → Prop := fun j bads' n e =>
    ((Q0 n e ∧ tb < n ∧ E.w tb = E.w 0 + BitVec.ofNat 64 la.tTab) ∧ ∀ y ∈ bads', y < n) ∧
      bads'.length = 64 + j ∧ SC bads' 64 ∧ TC bads' j
  have hL2 : ∀ j bads', Mono (L2 j bads') := fun j bads' n e n' e' hn he ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5, h6⟩ =>
    ⟨⟨⟨hQ0 n e n' e' hn he h1, by omega, h3⟩, fun y hy => by have := h4 y hy; omega⟩, h5, h6⟩
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range 12) _ L2 ?_ bads)
    (fun n e ⟨⟨⟨hQ, hbs⟩, hl, hsc⟩, htb, htbw⟩ => ⟨⟨⟨hQ.1, htb, htbw⟩, hbs⟩, by rw [hl], hsc,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩) fun _ _ _ h => h) fun bads' => ?_
  · intro j hj bads'
    simp only [List.length_range] at hj
    simp only [List.getElem_range]
    have hI := hL2 j bads'
    refine tri_bind E (tri_conseq E (tri_addC E _ hI tb (3 * j)) (fun n e h => ⟨h, h.1.1.2.1⟩)
      fun _ _ _ h => h) fun c => ?_
    let T : Nat → Nat → Prop := fun n e => L2 j bads' n e ∧ c < n ∧ E.w c = E.w tb + BitVec.ofNat 64 (3 * j)
    have hT : Mono T := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hI n e n' e' hn he h1, by omega, h3⟩
    refine tri_bind E (tri_conseq E (tri_assume E ((E.w one).getLsbD 0 = true) (valBad_grows ..)
      fun hen => tri_valBad E T hT one c (tTab.getD (j % 5) 0) hen)
      (fun n e h => ⟨hone n e h.1.1.1.1, h, h.1.1.1.1.1.2.1, h.2.1,
        h.1.1.1.1.2.2.2.1 _ (getD_mem (by rw [h.1.1.1.1.2.2.2.2.1]; omega))⟩) fun _ _ _ h => h) fun bb => ?_
    refine tri_ret E _ fun n e ⟨⟨⟨⟨hQ, hbs⟩, hl, hsc, htc⟩, hc, hcw⟩, hb, hval⟩ => ⟨_, rfl, ⟨hQ, fun y hy => ?_⟩,
      by simp [hl]; omega, fun a' ha' hbit => ?_, fun j' hj' hbit => ?_⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact hbs y hy
      · rw [List.mem_singleton.mp hy]; exact hb
    · rw [getD_append_lt _ _ _ _ (by omega)] at hbit
      exact hsc a' ha' hbit
    · by_cases h' : j' < j
      · rw [getD_append_lt _ _ _ _ (by omega)] at hbit
        exact htc j' h' hbit
      · have : j' = j := by omega
        subst this
        rw [getD_append_ge _ _ _ _ (by omega), hl, show 64 + j' - (64 + j') = 0 by omega] at hbit
        rw [← hQ.2.2, ← hcw, hval hbit, hQ.1.2.2.2.2.2.2 _ (Nat.mod_lt _ (by decide))]
  simp only [List.length_range]
  refine tri_bind E (tri_conseq E (tri_frame E (tri_orAll_all E bads') _ (hL2 12 bads'))
    (fun n e h => ⟨h.1.2, h⟩) fun _ _ _ h => h) fun bad => ?_
  refine tri_bind E (tri_trapIf E _ bad) fun _ => ?_
  refine tri_ret E _ fun n e ⟨⟨⟨hb, hclr⟩, ⟨_, hl, hsc, htc⟩⟩, htr⟩ => ?_
  have hall := hclr (htr hb)
  refine ⟨fun a ha => hsc a ha (hall _ (getD_mem (by omega))), fun j hj => htc j hj (hall _ (getD_mem (by omega)))⟩

#assert_std_axioms frobSrc_eq tri_frobProg

/-! ## The weight region's lane -/

/-- `idx3 b i` is `b + 3 i`. -/
theorem tri_idx3v (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (b i : Nat) :
    Tri E (fun n e => R n e ∧ b < n ∧ i < n) (idx3 b i)
      (fun a n e => R n e ∧ a < n ∧ E.w a = E.w b + BitVec.ofNat 64 (3 * (E.w i).toNat)) := by
  unfold idx3
  refine tri_bind E (tri_shift E _ i _) fun i2 => ?_
  refine tri_bind E (tri_add E _ i2 i) fun i3 => ?_
  refine tri_conseq E (tri_add E _ b i3) (fun _ _ h => h)
    fun a n e ⟨⟨⟨⟨hR', hb, hi⟩, hn2, hw2⟩, hn3, hw3⟩, hn, hw⟩ => ⟨hR _ _ _ _ (by omega) (Nat.le_refl _) hR', by omega,
      ?_⟩
  rw [hw (by omega) (by omega), hw3 (by omega) (by omega), hw2 (by omega),
    show (PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval (E.w i) = E.w i <<< 1 from
      PanZk.Zkvm.TransparentOpeningFe.eval_sll (E.w i) 1 (by decide)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

theorem tri_carryOff (E : Env) (P : Nat → Nat → Prop) (o : Nat) : ∀ l : List Nat,
    Tri E P (l.mapM fun k => SP.carryIn (o + k)) (fun ws n e => P n e ∧ ws = l.map fun k => 2 + (o + k))
  | [] => tri_ret E [] fun _ _ h => ⟨h, rfl⟩
  | k :: l => by
    rw [List.mapM_cons]
    refine tri_pure_bind E ?_
    exact tri_bind E (tri_carryOff E P o l) fun xs => tri_ret E _ fun n e ⟨h, hx⟩ => ⟨h, by rw [hx]; rfl⟩

/-- The field value of the carried words `o .. o + 4`. -/
def carriedExt (E : Env) (o : Nat) : BinExt320 := ofW ((List.range 5).map fun j => E.w (2 + (o + j)))

/-- Field values from the carried words `5 t .. 5 t + 4`, `t` in `l`. -/
theorem tri_carryExts (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) :
    ∀ l : List Nat, (∀ n e, R n e → ∀ t ∈ l, 2 + (5 * t + 5) ≤ n) → Tri E R (l.mapM fun t => do
        let ws ← (List.range 5).mapM fun k => SP.carryIn (5 * t + k)
        SP.extFromWords ws)
      (fun xs n e => R n e ∧ xs.length = l.length ∧ (∀ y ∈ xs, y < e) ∧
        ∀ k (hk : k < l.length), E.x (xs.getD k 0) = carriedExt E (5 * l[k]))
  | [], _ => tri_ret E [] fun _ _ h => ⟨h, rfl, fun _ hy => absurd hy List.not_mem_nil,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | t :: l, hb => by
    rw [List.mapM_cons]
    refine tri_bind E (tri_bind E (tri_carryOff E R (5 * t) (List.range 5)) fun ws =>
      tri_conseq E (tri_extFromWords E _ ws) (fun _ _ h => h)
        (Q' := fun x n e => R n e ∧ x < e ∧ E.x x = carriedExt E (5 * t))
        fun x n e ⟨⟨hRn, hws⟩, he, hx⟩ => ⟨hR n x n e (Nat.le_refl _) (by omega) hRn, by omega, by
          rw [hx (fun i hi => by
            rw [hws] at hi
            simp only [List.mem_map, List.mem_range] at hi
            obtain ⟨k, hk, rfl⟩ := hi
            have := hb n x hRn t List.mem_cons_self; omega), hws, List.map_map]
          rfl⟩) fun x => ?_
    have hR' : Mono fun n e => R n e ∧ x < e ∧ E.x x = carriedExt E (5 * t) :=
      fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hR n e n' e' hn he h1, by omega, h3⟩
    refine tri_bind E (tri_carryExts E _ hR' l fun n e h t' ht' => hb n e h.1 t' (List.mem_cons_of_mem _ ht'))
      fun xs => ?_
    refine tri_ret E _ fun n e ⟨⟨hRn, hx, hxv⟩, hl, hxs, hk⟩ => ⟨hRn, by simp [hl], fun y hy => ?_, fun k hk' => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hxs y hy
    · cases k with
      | zero => exact hxv
      | succ k => exact hk k (by simp at hk'; omega)

#assert_std_axioms tri_idx3v tri_carryOff tri_carryExts

/-- The weight region's program: `wSrc`'s body (`wSrc_eq`). -/
def wProg (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let ip ← SP.arg0
  let ci ← SP.arg1
  let wv := fd.wv
  let zf ← (List.range wv).mapM fun t => do
    let ws ← (List.range 5).mapM fun k => SP.carryIn (5 * t + k)
    SP.extFromWords ws
  let wfw ← (List.range 5).mapM fun k => SP.carryIn (5 * wv + k)
  let wf ← SP.extFromWords wfw
  let accw ← (List.range 5).mapM fun k => SP.carryIn (5 * wv + 5 + k)
  let acc0 ← SP.extFromWords accw
  let b ← SP.carryIn (5 * wv + 10)
  let pFC ← SP.carryIn (5 * wv + 11)
  let rp ← (List.range wv).mapM fun t => streamExt one (fd.rp t)
  let m63 ← SP.const 63#64
  let a ← SP.and ip m63
  let sb ← addC pFC la.sTab
  let sa ← idx3 sb a
  let tb ← addC pFC la.tTab
  let ta ← idx3 tb b
  let mut acc := acc0
  for k in List.range wPer do
    let sc ← addC sa (3 * k)
    let s ← readVal one sc
    let tc ← addC ta (3 * k)
    let tv ← readVal one tc
    let mut p ← SP.extLinC 0 [(wf, k, 1)]
    for t in List.range wv do
      let f ← SP.extLinC 1 [(rp.getD t 0, 0, 1), (zf.getD t 0, k, 1)]
      p ← SP.extMul p f
    let st ← SP.extMul s tv
    let term ← SP.extMul st p
    acc ← SP.extAdd acc term
  let ipn ← SP.addK ip (BitVec.ofNat 64 wPer)
  let c320 ← SP.const 320#64
  let more ← SP.ltu ipn c320
  let fin ← SP.not more
  let b4 ← SP.addK b (BitVec.ofNat 64 (wPer % 5))
  let c5 ← SP.const 5#64
  let lt5 ← SP.ltu b4 c5
  let b5 ← SP.sub b4 c5
  let bn ← SP.mux lt5 b4 b5
  let zfn ← (zf.mapM fun x => do
    let y ← SP.extLinC 0 [(x, wPer, 1)]
    SP.extToWords y)
  let wfn ← SP.extLinC 0 [(wf, wPer, 1)]
  let wfnw ← SP.extToWords wfn
  let accnw ← SP.extToWords acc
  let wb ← addC pFC la.w
  let wa ← idx3 wb ci
  let badW0 ← valBad fin wa acc
  let badW ← SP.and badW0 fin
  SP.trapIf (if ck.wsum then badW else z)
  let r ← SP.callNext more selfId ipn ci (zfn.flatten ++ wfnw ++ accnw ++ [bn, pFC])
  SP.mux more r one

theorem wSrc_eq (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) :
    wSrc rid fd la ck = SP.regionC rid "binpcs_wsum" 1 (5 * fd.wv + 12) (wProg rid fd la ck) := rfl

/-- Term `k`'s product: `w^(2^k) Π_{t < wv} (1 + r'_t + z_t^(2^k))`, in the lane's order. -/
def wP (wv : Nat) (rp zf : Nat → BinExt320) (k : Nat) (wf : BinExt320) : BinExt320 :=
  (List.range wv).foldl (fun p t => CommRingOps.mul p
    (CommRingOps.add (CommRingOps.add CommRingOps.one (rp t)) (frob k (zf t)))) (frob k wf)

/-- The sum after a lane's first `m` terms: term `k` is `sT ((ip + k) mod 64) tT ((ip + k) mod 5)` times
its product. -/
def wSum (α : BinExt320) (wv : Nat) (rp zf : Nat → BinExt320) (wf acc : BinExt320) (ip m : Nat) : BinExt320 :=
  (List.range m).foldl (fun acc k => CommRingOps.add acc
    (CommRingOps.mul (CommRingOps.mul (sT α ((ip + k) % 64)) (tT α ((ip + k) % 5))) (wP wv rp zf k wf))) acc

/-- A lane's sum, from its carried words. -/
def wV (E : Env) (fd : FdShape) : BinExt320 :=
  wSum (extW (heapStream E.heap 0#64) fd.alpha) fd.wv (fun t => extW (heapStream E.heap 0#64) (fd.rp t))
    (fun t => carriedExt E (5 * t)) (carriedExt E (5 * fd.wv)) (carriedExt E (5 * fd.wv + 5)) (E.w 0).toNat 8

/-- The next lane's term counter modulo `5`. -/
def bNext (b : BitVec 64) : BitVec 64 := if (b + 3#64).toNat < 5 then b + 3#64 else b + 3#64 - 5#64

/-- **What a lane of the weight region establishes**, its first term `E.w 0`, its claim `E.w 1`, its
codeword cell carried last: the lane's sum goes to the next lane with the carried values raised to
the `2^8`, or, past term `320`, is the advice value at the codeword cell plus `la.w + 3 ci`. -/
def WLane (E : Env) (rid : Nat) (fd : FdShape) (la : AdvLay) : Prop :=
  ((E.w 0 + BitVec.ofNat 64 8).toNat < 320 → Called E (BitVec.ofNat 64 rid) (E.w 0 + BitVec.ofNat 64 8) (E.w 1)
    (((List.range fd.wv).flatMap fun t => limbs (frob 8 (carriedExt E (5 * t)))) ++
      limbs (frob 8 (carriedExt E (5 * fd.wv))) ++ limbs (wV E fd) ++
      [bNext (E.w (2 + (5 * fd.wv + 10))), E.w (2 + (5 * fd.wv + 11))])) ∧
  (¬ (E.w 0 + BitVec.ofNat 64 8).toNat < 320 → advVal E.heap (E.w (2 + (5 * fd.wv + 11)) + BitVec.ofNat 64 la.w +
    BitVec.ofNat 64 (3 * (E.w 1).toNat)) = wV E fd)

theorem wSum_succ (α : BinExt320) (wv : Nat) (rp zf : Nat → BinExt320) (wf acc : BinExt320) (ip m : Nat) :
    wSum α wv rp zf wf acc ip (m + 1) = CommRingOps.add (wSum α wv rp zf wf acc ip m)
      (CommRingOps.mul (CommRingOps.mul (sT α ((ip + m) % 64)) (tT α ((ip + m) % 5))) (wP wv rp zf m wf)) := by
  unfold wSum
  rw [List.range_succ, List.foldl_append]
  rfl

theorem wP_succ (wv : Nat) (rp zf : Nat → BinExt320) (k : Nat) (wf : BinExt320) :
    wP (wv + 1) rp zf k wf = CommRingOps.mul (wP wv rp zf k wf)
      (CommRingOps.add (CommRingOps.add CommRingOps.one (rp wv)) (frob k (zf wv))) := by
  unfold wP
  rw [List.range_succ, List.foldl_append]
  rfl

theorem toNat_and63 (x : BitVec 64) : (x &&& 63#64).toNat = x.toNat % 64 := by
  rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

#assert_std_axioms wSrc_eq wSum_succ wP_succ toNat_and63

/-- Field values raised to the `2^8` and spread to words: the words are the limbs. -/
theorem tri_frob8Words (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) :
    ∀ l : List Nat, (∀ n e, R n e → ∀ x ∈ l, x < e) → Tri E R (l.mapM fun x => do
        let y ← SP.extLinC 0 [(x, 8, 1)]
        SP.extToWords y)
      (fun ys n e => R n e ∧ (∀ y ∈ ys.flatten, y < n) ∧
        ys.map (fun w => w.map E.w) = l.map fun x => limbs (frob 8 (E.x x)))
  | [], _ => tri_ret E [] fun _ _ h => ⟨h, fun _ hy => absurd hy (by simp), rfl⟩
  | x :: l, hb => by
    rw [List.mapM_cons]
    let Qx : List Nat → Nat → Nat → Prop := fun w n e => R n e ∧ (∀ y ∈ w, y < n) ∧
      w.map E.w = limbs (frob 8 (E.x x))
    refine tri_bind E (R := Qx) (tri_bind E (tri_extLinC E R 0 [(x, 8, 1)]) fun y =>
      tri_conseq E (tri_extToWords E _ y) (fun _ _ h => h) fun w n e ⟨a, ⟨hRa, he, hy⟩, hw, hn, hlim⟩ => ?_) fun w => ?_
    · have hxa : x < y := hb a y hRa x List.mem_cons_self
      have hval := hy fun t ht => by rw [List.mem_singleton.mp ht]; exact hxa
      refine ⟨hR a y n e (by omega) (by omega) hRa, fun y' hy' => by rw [hw] at hy'; simp at hy'; omega, ?_⟩
      · rw [hw, PanZk.Zkvm.TransparentOpeningFe.map_limbs E a _ (hlim (by omega)), hval, linVal_frob1,
          PanZk.Zkvm.BinExtRecursion.frob_eq_npow]
    have hR' : Mono (Qx w) := fun n e n' e' hn he ⟨h1, h2, h3⟩ =>
      ⟨hR n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega, h3⟩
    refine tri_bind E (tri_frob8Words E (Qx w) hR' l fun n e h x' hx' => hb n e h.1 x' (List.mem_cons_of_mem _ hx'))
      fun ys => ?_
    refine tri_ret E _ fun n e ⟨⟨hRn, hw, hwv⟩, hys, hmap⟩ => ⟨hRn, fun y hy => ?_, ?_⟩
    · rw [List.flatten_cons, List.mem_append] at hy
      rcases hy with hy | hy
      · exact hw y hy
      · exact hys y hy
    · rw [List.map_cons, List.map_cons, hmap, hwv]

#assert_std_axioms tri_frob8Words

set_option maxHeartbeats 8000000 in
/-- **A lane of the weight region** (`wProg`), from its carried words, its first term `ip0` a multiple
of `8` below `320`, its term counter `b0 = ip0 mod 5` and the Frobenius tables at its codeword cell
`p0`: `WLane`. -/
theorem tri_wProg (E : Env) (rid : Nat) (fd : FdShape) (la : AdvLay) (ip0 b0 p0 : BitVec 64)
    (hip : ip0.toNat % 8 = 0) (hip2 : ip0.toNat < 320) (hb0 : b0.toNat = ip0.toNat % 5)
    (hfrob : FrobAt E.heap p0 la (extW (heapStream E.heap 0#64) fd.alpha)) :
    Tri E (fun n _ => 14 + 5 * fd.wv ≤ n ∧ E.w 0 = ip0 ∧ E.w (2 + (5 * fd.wv + 10)) = b0 ∧
      E.w (2 + (5 * fd.wv + 11)) = p0) (wProg rid fd la {}) (fun _ _ _ => WLane E rid fd la) := by
  let W := heapStream E.heap 0#64
  let α := extW W fd.alpha
  let wv := fd.wv
  unfold wProg
  dsimp only
  refine tri_bind E (tri_const E _ 1#64) fun one => ?_
  refine tri_bind E (tri_const E _ 0#64) fun z => ?_
  refine tri_bind E (tri_const E _ (BitVec.ofNat 64 rid)) fun selfId => ?_
  let B : Nat → Nat → Prop := fun n _ => 14 + 5 * fd.wv ≤ n ∧ E.w 0 = ip0 ∧ E.w (2 + (5 * fd.wv + 10)) = b0 ∧
    E.w (2 + (5 * fd.wv + 11)) = p0 ∧ one < n ∧ E.w one = 1#64 ∧ z < n ∧ E.w z = 0#64 ∧ selfId < n ∧
    E.w selfId = BitVec.ofNat 64 rid ∧ 2 + (5 * fd.wv + 11) < one
  have hB : Mono B := fun _ _ _ _ h _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ =>
    ⟨by omega, h2, h3, h4, by omega, h6, by omega, h8, by omega, h10, h11⟩
  refine tri_conseq E (P := B) ?_ (fun n e ⟨⟨⟨⟨h14, h0, hb, hp⟩, h1, hw1⟩, h2, hw2⟩, h3, hw3⟩ =>
    ⟨by omega, h0, hb, hp, by omega, hw1, by omega, hw2, by omega, hw3, by omega⟩) fun _ _ _ h => h
  have hone : ∀ n e, B n e → one < n ∧ E.w one = 1#64 := fun _ _ h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  -- the carried values
  refine tri_bind E (tri_carryExts E B hB (List.range fd.wv) fun n e h t ht => by
    have := List.mem_range.mp ht; have := h.1; omega) fun zf => ?_
  let B1 : Nat → Nat → Prop := fun n e => B n e ∧ zf.length = fd.wv ∧ (∀ y ∈ zf, y < e) ∧
    ∀ t < fd.wv, E.x (zf.getD t 0) = carriedExt E (5 * t)
  have hB1 : Mono B1 := fun n e n' e' hn he ⟨h1, h2, h3, h4⟩ =>
    ⟨hB n e n' e' hn he h1, h2, fun y hy => by have := h3 y hy; omega, h4⟩
  refine tri_conseq E (P := B1) ?_ (fun n e ⟨h, hl, hy, hk⟩ => ⟨h, by simpa using hl, hy, fun t ht => by
    rw [hk t (by simpa using ht), List.getElem_range]⟩) fun _ _ _ h => h
  refine tri_bind E (tri_carryOff E B1 (5 * fd.wv) (List.range 5)) fun wfw => ?_
  refine tri_bind E (tri_extFromWords E _ wfw) fun wf => ?_
  refine tri_bind E (tri_carryOff E _ (5 * fd.wv + 5) (List.range 5)) fun accw => ?_
  refine tri_bind E (tri_extFromWords E _ accw) fun acc0 => ?_
  let B2 : Nat → Nat → Prop := fun n e => B1 n e ∧ wf < e ∧ acc0 < e ∧ E.x wf = carriedExt E (5 * fd.wv) ∧
    E.x acc0 = carriedExt E (5 * fd.wv + 5)
  have hB2 : Mono B2 := fun n e n' e' hn he ⟨h1, h2, h3, h4⟩ =>
    ⟨hB1 n e n' e' hn he h1, by omega, by omega, h4⟩
  refine tri_conseq E (P := B2) ?_ (fun n e ⟨⟨⟨⟨hB1', hwfw⟩, he1, hwf⟩, haccw⟩, he2, hacc⟩ => ?_) fun _ _ _ h => h
  rotate_left
  · have h14 := hB1'.1.1
    have hw : ∀ o, o + 5 ≤ 5 * fd.wv + 10 → ∀ i ∈ (List.range 5).map (fun k => 2 + (o + k)), i < n := fun o ho i hi => by
      simp only [List.mem_map, List.mem_range] at hi
      obtain ⟨k, hk, rfl⟩ := hi; omega
    refine ⟨hB1 n wf n e (Nat.le_refl _) (by omega) hB1', by omega, by omega, ?_, ?_⟩
    · rw [hwf (by rw [hwfw]; exact hw _ (by omega)), hwfw, List.map_map]; rfl
    · rw [hacc (by rw [haccw]; exact hw _ (by omega)), haccw, List.map_map]; rfl
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  -- the coins
  refine tri_bind E (PanZk.Zkvm.TransparentOpeningFe.tri_streamExts E B2 hB2 one fd.rp
    (fun n e h => hone n e h.1.1) (List.range fd.wv)) fun rp => ?_
  let B3 : Nat → Nat → Prop := fun n e => B2 n e ∧ rp.length = fd.wv ∧ (∀ y ∈ rp, y < e) ∧
    ∀ t < fd.wv, E.x (rp.getD t 0) = extW W (fd.rp t)
  have hB3 : Mono B3 := fun n e n' e' hn he ⟨h1, h2, h3, h4⟩ =>
    ⟨hB2 n e n' e' hn he h1, h2, fun y hy => by have := h3 y hy; omega, h4⟩
  refine tri_conseq E (P := B3) ?_ (fun n e ⟨h, hl, hy, hk⟩ => ⟨h, by simpa using hl, hy, fun t ht => by
    rw [hk t (by simpa using ht), List.getElem_range]⟩) fun _ _ _ h => h
  -- the table cells
  refine tri_bind E (tri_const E _ 63#64) fun m63 => ?_
  refine tri_bind E (PanZk.Zkvm.TransparentOpeningFe.tri_and E _ 0 m63) fun a => ?_
  let B4 : Nat → Nat → Prop := fun n e => B3 n e ∧ a < n ∧ (E.w a).toNat = ip0.toNat % 64
  have hB4 : Mono B4 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hB3 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := B4) ?_ (fun n e ⟨⟨hB3', hm, hmw⟩, hn, hw⟩ => ⟨hB3 m63 e n e (by omega) (Nat.le_refl _) hB3', by omega, by
      have h14 := hB3'.1.1.1.1
      rw [hw (by omega) (by omega), hmw, toNat_and63, hB3'.1.1.1.2.1]⟩) fun _ _ _ h => h
  refine tri_bind E (tri_conseq E (tri_addC E B4 hB4 _ la.sTab) (fun n e h => ⟨h, by have := h.1.1.1.1.1; omega⟩)
    fun _ _ _ h => h) fun sb => ?_
  refine tri_bind E (tri_conseq E (tri_idx3v E _ (fun n e n' e' hn he ⟨h1, h2, h3⟩ =>
      (⟨hB4 n e n' e' hn he h1, by omega, h3⟩ : B4 n' e' ∧ sb < n' ∧ _)) sb a)
    (fun n e h => ⟨h, h.2.1, h.1.2.1⟩) fun _ _ _ h => h) fun sa => ?_
  let B5 : Nat → Nat → Prop := fun n e => B4 n e ∧ sa < n ∧
    E.w sa = p0 + BitVec.ofNat 64 la.sTab + BitVec.ofNat 64 (3 * (ip0.toNat % 64))
  have hB5 : Mono B5 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hB4 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := B5) ?_ (fun n e ⟨⟨hB4', hsb, hsbw⟩, hsa, hsaw⟩ => ⟨hB4', hsa, by
    rw [hsaw, hsbw, hB4'.2.2, hB4'.1.1.1.1.2.2.2.1]⟩) fun _ _ _ h => h
  refine tri_bind E (tri_conseq E (tri_addC E B5 hB5 _ la.tTab) (fun n e h => ⟨h, by have := h.1.1.1.1.1.1; omega⟩)
    fun _ _ _ h => h) fun tb => ?_
  refine tri_bind E (tri_conseq E (tri_idx3v E _ (fun n e n' e' hn he ⟨h1, h2, h3⟩ =>
      (⟨hB5 n e n' e' hn he h1, by omega, h3⟩ : B5 n' e' ∧ tb < n' ∧ _)) tb _)
    (fun n e h => ⟨h, h.2.1, by have := h.1.1.1.1.1.1.1; omega⟩) fun _ _ _ h => h) fun ta => ?_
  let B6 : Nat → Nat → Prop := fun n e => B5 n e ∧ ta < n ∧
    E.w ta = p0 + BitVec.ofNat 64 la.tTab + BitVec.ofNat 64 (3 * (ip0.toNat % 5))
  have hB6 : Mono B6 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hB5 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := B6) ?_ (fun n e ⟨⟨hB5', htb, htbw⟩, hta, htaw⟩ => ⟨hB5', hta, by
    have hB0 := hB5'.1.1.1.1.1
    rw [htaw, htbw, hB0.2.2.1, hB0.2.2.2.1, hb0]⟩) fun _ _ _ h => h
  -- the table values the eight terms read
  have hsT : ∀ k < 8, advVal E.heap (p0 + BitVec.ofNat 64 la.sTab + BitVec.ofNat 64 (3 * (ip0.toNat % 64)) +
      BitVec.ofNat 64 (3 * k)) = sT α ((ip0.toNat + k) % 64) := fun k hk => by
    rw [BitVec.add_assoc (p0 + _), BitVec.ofNat_add_ofNat, ← Nat.mul_add, hfrob.1 _ (by omega)]
    congr 1; omega
  have htT : ∀ k < 8, advVal E.heap (p0 + BitVec.ofNat 64 la.tTab + BitVec.ofNat 64 (3 * (ip0.toNat % 5)) +
      BitVec.ofNat 64 (3 * k)) = tT α ((ip0.toNat + k) % 5) := fun k hk => by
    rw [BitVec.add_assoc (p0 + _), BitVec.ofNat_add_ofNat, ← Nat.mul_add, hfrob.2 _ (by omega)]
    congr 1; omega
  -- the eight terms
  let rpf : Nat → BinExt320 := fun t => extW W (fd.rp t)
  let zff : Nat → BinExt320 := fun t => carriedExt E (5 * t)
  let K : Nat → Nat → Nat → Nat → Prop := fun k acc n e => B6 n e ∧ acc < e ∧
    E.x acc = wSum α fd.wv rpf zff (carriedExt E (5 * fd.wv)) (carriedExt E (5 * fd.wv + 5)) ip0.toNat k
  have hK : ∀ k acc, Mono (K k acc) := fun k acc n e n' e' hn he ⟨h1, h2, h3⟩ =>
    ⟨hB6 n e n' e' hn he h1, by omega, h3⟩
  refine tri_bind E (tri_conseq E (tri_forIn E (List.range 8) _ K ?_ acc0)
    (fun n e h => ⟨h, h.1.1.1.1.2.2.1, h.1.1.1.1.2.2.2.2⟩) fun _ _ _ h => h) fun acc => ?_
  · intro k hk acc
    simp only [List.length_range] at hk
    simp only [List.getElem_range]
    have hKk := hK k acc
    refine tri_bind E (tri_conseq E (tri_addC E _ hKk sa (3 * k)) (fun n e h => ⟨h, h.1.1.2.1⟩)
      fun _ _ _ h => h) fun sc => ?_
    refine tri_bind E (tri_conseq E (TransparentOpeningField.tri_readVal1 E _ (fun n e n' e' hn he ⟨h1, h2, h3⟩ =>
        (⟨hKk n e n' e' hn he h1, by omega, h3⟩ : K k acc n' e' ∧ sc < n' ∧ _)) one sc
        (fun n e h => hone n e h.1.1.1.1.1.1.1.1)) (fun n e h => ⟨h, h.2.1⟩) fun _ _ _ h => h) fun sv => ?_
    let K1 : Nat → Nat → Prop := fun n e => K k acc n e ∧ sv < e ∧ E.x sv = sT α ((ip0.toNat + k) % 64)
    have hK1 : Mono K1 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hKk n e n' e' hn he h1, by omega, h3⟩
    refine tri_conseq E (P := K1) ?_ (fun n e ⟨⟨hK', hsc, hscw⟩, hsv, hsvx⟩ => ⟨hK', hsv, by
      rw [hsvx, hscw, hK'.1.1.2.2, hsT k hk]⟩) fun _ _ _ h => h
    refine tri_bind E (tri_conseq E (tri_addC E _ hK1 ta (3 * k)) (fun n e h => ⟨h, h.1.1.2.1⟩)
      fun _ _ _ h => h) fun tc => ?_
    refine tri_bind E (tri_conseq E (TransparentOpeningField.tri_readVal1 E _ (fun n e n' e' hn he ⟨h1, h2, h3⟩ =>
        (⟨hK1 n e n' e' hn he h1, by omega, h3⟩ : K1 n' e' ∧ tc < n' ∧ _)) one tc
        (fun n e h => hone n e h.1.1.1.1.1.1.1.1.1)) (fun n e h => ⟨h, h.2.1⟩) fun _ _ _ h => h) fun tv => ?_
    let K2 : Nat → Nat → Prop := fun n e => K1 n e ∧ tv < e ∧ E.x tv = tT α ((ip0.toNat + k) % 5)
    have hK2 : Mono K2 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hK1 n e n' e' hn he h1, by omega, h3⟩
    refine tri_conseq E (P := K2) ?_ (fun n e ⟨⟨hK1', htc, htcw⟩, htv, htvx⟩ => ⟨hK1', htv, by
      rw [htvx, htcw, hK1'.1.1.2.2, htT k hk]⟩) fun _ _ _ h => h
    have hB2of : ∀ n e, K2 n e → B2 n e := fun n e h => h.1.1.1.1.1.1.1
    refine tri_bind E (tri_extLinC E K2 0 [(wf, k, 1)]) fun p => ?_
    let J : Nat → Nat → Nat → Nat → Prop := fun t p n e => K2 n e ∧ p < e ∧
      E.x p = wP t rpf zff k (carriedExt E (5 * fd.wv))
    have hJ : ∀ t p, Mono (J t p) := fun t p n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hK2 n e n' e' hn he h1, by omega, h3⟩
    refine tri_bind E (tri_conseq E (tri_forIn E (List.range fd.wv) _ J ?_ p)
      (fun n e ⟨hK2', he, hp⟩ => ⟨hK2 n p n e (Nat.le_refl _) (by omega) hK2', by omega, by
        rw [hp fun t ht => by rw [List.mem_singleton.mp ht]; exact (hB2of n p hK2').2.1, linVal_frob1,
          (hB2of n p hK2').2.2.2.1, ← PanZk.Zkvm.BinExtRecursion.frob_eq_npow]
        rfl⟩) fun _ _ _ h => h) fun pr => ?_
    · intro t ht pr
      simp only [List.length_range] at ht
      simp only [List.getElem_range]
      refine tri_bind E (tri_extLinC E _ 1 _) fun f => ?_
      refine tri_bind E (tri_extMul E _ pr f) fun pr' => ?_
      refine tri_ret E _ fun n e ⟨⟨⟨hK2', hpr, hprx⟩, he1, hf⟩, he2, hpr'⟩ => ⟨_, rfl, ?_⟩
      have hB3' := hK2'.1.1.1.1.1.1
      have hrp : rp.getD t 0 < f := hB3'.2.2.1 _ (getD_mem (by rw [hB3'.2.1]; exact ht))
      have hzf : zf.getD t 0 < f := hB3'.1.1.2.2.1 _ (getD_mem (by rw [hB3'.1.1.2.1]; exact ht))
      refine ⟨hK2 n f n e (Nat.le_refl _) (by omega) hK2', by omega, ?_⟩
      rw [hpr' (by omega) (by omega), hprx, hf (fun t' ht' => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
          rcases ht' with rfl | rfl
          · exact hrp
          · exact hzf),
        wP_succ]
      show CommRingOps.mul _ (CommRingOps.add (CommRingOps.add CommRingOps.one
        (CommRingOps.mul CommRingOps.one (frob 0 (E.x (rp.getD t 0)))))
        (CommRingOps.mul CommRingOps.one (frob k (E.x (zf.getD t 0))))) = _
      rw [LawfulCommRing.one_mul, LawfulCommRing.one_mul, hB3'.2.2.2 t ht, hB3'.1.1.2.2.2 t ht]
      rfl
    simp only [List.length_range]
    refine tri_bind E (tri_extMul E _ sv tv) fun st => ?_
    refine tri_bind E (tri_extMul E _ st pr) fun term => ?_
    refine tri_bind E (tri_extAdd E _ acc term) fun acc' => ?_
    refine tri_ret E _ fun n e ⟨⟨⟨⟨hK2', hpr, hprx⟩, he1, hst⟩, he2, hterm⟩, he3, hacc'⟩ => ⟨_, rfl, ?_⟩
    obtain ⟨⟨hK', hsv, hsvx⟩, htv, htvx⟩ := hK2'
    refine ⟨hB6 n st n e (Nat.le_refl _) (by omega) hK'.1, by omega, ?_⟩
    rw [hacc' (by have := hK'.2.1; omega) (by omega), hterm (by omega) (by omega), hst (by omega) (by omega),
      hK'.2.2, hsvx, htvx, hprx, wSum_succ]
    rfl
  -- the next lane's arguments
  simp only [List.length_range]
  let D0 : Nat → Nat → Prop := K 8 acc
  have hD0 : Mono D0 := hK 8 acc
  have hBof : ∀ n e, D0 n e → B n e := fun n e h => h.1.1.1.1.1.1.1
  refine tri_bind E (tri_addK E D0 0 _) fun ipn => ?_
  let D1 : Nat → Nat → Prop := fun n e => D0 n e ∧ ipn < n ∧ E.w ipn = E.w 0 + BitVec.ofNat 64 8
  have hD1 : Mono D1 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hD0 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := D1) ?_ (fun n e ⟨⟨b, hDb, hb⟩, hn, hw⟩ =>
    ⟨hD0 b e n e (by omega) (Nat.le_refl _) hDb, by omega, hw (by have := (hBof b e hDb).1; omega)⟩)
    fun _ _ _ h => h
  refine tri_bind E (tri_const E _ 320#64) fun c320 => ?_
  refine tri_bind E (PanZk.Zkvm.TransparentOpeningFe.tri_ltu E _ ipn c320) fun more => ?_
  let D2 : Nat → Nat → Prop := fun n e => D1 n e ∧ more < n ∧
    E.w more = maskOf (decide ((E.w 0 + BitVec.ofNat 64 8).toNat < 320))
  have hD2 : Mono D2 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hD1 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := D2) ?_ (fun n e ⟨⟨hD1', hc, hcw⟩, hn, hw⟩ =>
    ⟨hD1 more e n e (by omega) (Nat.le_refl _) (hD1 c320 e more e (by omega) (Nat.le_refl _) hD1'), by omega, by
      rw [hw (by have := hD1'.2.1; omega) (by omega), hD1'.2.2, hcw]; rfl⟩) fun _ _ _ h => h
  refine tri_bind E (PanZk.Zkvm.TransparentOpeningFe.tri_not E D2 more) fun fin => ?_
  let D3 : Nat → Nat → Prop := fun n e => D2 n e ∧ fin < n ∧ E.w fin = ~~~E.w more
  have hD3 : Mono D3 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hD2 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := D3) ?_ (fun n e ⟨hD2', hn, hw⟩ =>
    ⟨hD2 fin e n e (by omega) (Nat.le_refl _) hD2', by omega, hw hD2'.2.1⟩) fun _ _ _ h => h
  refine tri_bind E (tri_addK E D3 _ _) fun b4 => ?_
  refine tri_bind E (tri_const E _ 5#64) fun c5 => ?_
  refine tri_bind E (PanZk.Zkvm.TransparentOpeningFe.tri_ltu E _ b4 c5) fun lt5 => ?_
  refine tri_bind E (tri_sub E _ b4 c5) fun b5 => ?_
  refine tri_bind E (tri_mux E _ lt5 b4 b5) fun bn => ?_
  let D4 : Nat → Nat → Prop := fun n e => D3 n e ∧ bn < n ∧ E.w bn = bNext b0
  have hD4 : Mono D4 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hD3 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := D4) ?_ (fun n e ⟨⟨⟨⟨⟨⟨b, hDb, hb⟩, hn4, hw4⟩, hc5, hw5⟩, hnl, hwl⟩, hn5, hw5'⟩, hn, hw⟩ => ?_)
    fun _ _ _ h => h
  rotate_left
  · have hB' := hBof b e hDb.1.1.1
    have h4 : E.w b4 = b0 + 3#64 := by
      rw [hw4 (by omega), hB'.2.2.1]; rfl
    refine ⟨hD3 b e n e (by omega) (Nat.le_refl _) hDb, by omega, ?_⟩
    rw [hw (by omega) (by omega) (by omega), hwl (by omega) (by omega), hw5' (by omega) (by omega), hw5, h4,
      PanZk.Zkvm.TransparentReplay.maskOf_bit]
    unfold bNext
    by_cases hlt : (b0 + 3#64).toNat < 5
    · simp [hlt]
    · simp [hlt]
  -- the carried values raised to the `2^8`
  refine tri_bind E (tri_frob8Words E D4 hD4 zf fun n e h x hx => h.1.1.1.1.1.1.1.1.1.1.2.2.1 x hx) fun zfn => ?_
  let D5 : Nat → Nat → Prop := fun n e => D4 n e ∧ (∀ y ∈ zfn.flatten, y < n) ∧
    zfn.map (fun w => w.map E.w) = zf.map fun x => limbs (frob 8 (E.x x))
  have hD5 : Mono D5 := fun n e n' e' hn he ⟨h1, h2, h3⟩ =>
    ⟨hD4 n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega, h3⟩
  refine tri_bind E (tri_extLinC E D5 0 [(wf, wPer, 1)]) fun wfn => ?_
  refine tri_bind E (tri_conseq E (tri_extToWords E _ wfn) (fun _ _ h => h)
    (Q' := fun w n e => D5 n e ∧ (∀ y ∈ w, y < n) ∧ w.map E.w = limbs (frob 8 (carriedExt E (5 * fd.wv))))
    fun w n e ⟨a, ⟨hDa, he, hy⟩, hw, hn, hlim⟩ => ?_) fun wfnw => ?_
  · have hB2' := hDa.1.1.1.1.1.1.1.1.1.1
    have hval := hy fun t ht => by rw [List.mem_singleton.mp ht]; exact hB2'.2.1
    refine ⟨hD5 a wfn n e (by omega) (by omega) hDa, fun y' hy' => by rw [hw] at hy'; simp at hy'; omega, ?_⟩
    rw [hw, PanZk.Zkvm.TransparentOpeningFe.map_limbs E a _ (hlim (by omega)), hval, linVal_frob1, hB2'.2.2.2.1,
      PanZk.Zkvm.BinExtRecursion.frob_eq_npow]
    rfl
  refine tri_bind E (tri_extToWords E _ acc) fun accnw => ?_
  let D6 : Nat → Nat → Prop := fun n e => D5 n e ∧ (∀ y ∈ wfnw, y < n) ∧
    wfnw.map E.w = limbs (frob 8 (carriedExt E (5 * fd.wv))) ∧ (∀ y ∈ accnw, y < n) ∧
    accnw.map E.w = limbs (wV E fd)
  have hD6 : Mono D6 := fun n e n' e' hn he ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨hD5 n e n' e' hn he h1, fun y hy => by have := h2 y hy; omega, h3, fun y hy => by have := h4 y hy; omega, h5⟩
  refine tri_conseq E (P := D6) ?_ (fun n e ⟨a, ⟨hDa, hw1, hw2⟩, hacw, hn, hlim⟩ => ?_) fun _ _ _ h => h
  rotate_left
  · have hK8 := hDa.1.1.1.1.1
    refine ⟨hD5 a e n e (by omega) (Nat.le_refl _) hDa, fun y hy => by have := hw1 y hy; omega, hw2,
      fun y hy => by rw [hacw] at hy; simp at hy; omega, ?_⟩
    rw [hacw, PanZk.Zkvm.TransparentOpeningFe.map_limbs E a _ (hlim (by have := hK8.2.1; omega)), hK8.2.2]
    unfold wV
    rw [(hBof _ _ hK8).2.1]
  -- the last lane's check
  have hD6B : ∀ n e, D6 n e → B n e := fun n e h => hBof n e h.1.1.1.1.1.1
  refine tri_bind E (tri_conseq E (tri_addC E D6 hD6 _ la.w) (fun n e h => ⟨h, by
    have := (hD6B _ _ h).1; omega⟩) fun _ _ _ h => h) fun wb => ?_
  refine tri_bind E (tri_conseq E (tri_idx3v E _ (fun n e n' e' hn he ⟨h1, h2, h3⟩ =>
      (⟨hD6 n e n' e' hn he h1, by omega, h3⟩ : D6 n' e' ∧ wb < n' ∧ _)) wb 1)
    (fun n e h => ⟨h, h.2.1, by have := (hD6B _ _ h.1).1; omega⟩) fun _ _ _ h => h) fun wa => ?_
  let D7 : Nat → Nat → Prop := fun n e => D6 n e ∧ wa < n ∧
    E.w wa = p0 + BitVec.ofNat 64 la.w + BitVec.ofNat 64 (3 * (E.w 1).toNat)
  have hD7 : Mono D7 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hD6 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := D7) ?_ (fun n e ⟨⟨hD6', hwb, hwbw⟩, hwa, hwaw⟩ => ⟨hD6', hwa, by
    rw [hwaw, hwbw, (hD6B _ _ hD6').2.2.2.1]⟩) fun _ _ _ h => h
  refine tri_bind E (tri_conseq E (PanZk.Zkvm.TransparentOpeningFe.tri_valBadC E D7 hD7 fin wa acc)
    (fun n e h => ⟨h, h.1.1.1.1.2.1, h.2.1, h.1.1.1.1.1.1.1.2.1⟩) fun _ _ _ h => h) fun bad0 => ?_
  refine tri_bind E (PanZk.Zkvm.TransparentOpeningFe.tri_and E _ bad0 fin) fun bad => ?_
  refine tri_bind E (tri_trapIf E _ bad) fun _ => ?_
  let Fin : Prop := ¬ (E.w 0 + BitVec.ofNat 64 8).toNat < 320 → advVal E.heap (E.w (2 + (5 * fd.wv + 11)) +
    BitVec.ofNat 64 la.w + BitVec.ofNat 64 (3 * (E.w 1).toNat)) = wV E fd
  let G : Nat → Nat → Prop := fun n e => D6 n e ∧ Fin
  have hG : Mono G := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hD6 n e n' e' hn he h1, h2⟩
  refine tri_conseq E (P := G) ?_ (fun n e ⟨⟨⟨hD7', hb0', hval⟩, hn, hbw⟩, htr⟩ => ?_) fun _ _ _ h => h
  rotate_left
  · obtain ⟨hD6', hwa, hwaw⟩ := hD7'
    refine ⟨hD6 bad e n e (by omega) (Nat.le_refl _) hD6', fun hge => ?_⟩
    have hD3' := hD6'.1.1.1
    have hfin : (E.w fin).getLsbD 0 = true := by
      rw [hD3'.2.2, PanZk.Zkvm.TransparentOpeningSig.getLsbD_not0, hD3'.1.2.2,
        PanZk.Zkvm.TransparentReplay.maskOf_bit, decide_eq_false hge]; rfl
    have hbad := htr (by omega)
    rw [hbw (by omega) (by omega), BitVec.getLsbD_and, hfin, Bool.and_true] at hbad
    have hacc := hD6'.2.2.2.2
    rw [(hD6B _ _ hD6').2.2.2.1, ← hwaw, hval hfin hbad, hD6'.1.1.1.1.1.1.2.2]
    unfold wV
    rw [(hD6B _ _ hD6').2.1]
  -- the call of the next lane
  refine tri_bind E (tri_conseq E (tri_calledNext E G hG more selfId ipn 1
    (zfn.flatten ++ wfnw ++ accnw ++ [bn, 2 + (5 * fd.wv + 11)])) (fun n e h => ?_) fun _ _ _ h => h) fun _ => ?_
  · have hB' := hD6B _ _ h.1
    have hD4' := h.1.1.1
    refine ⟨h, hD4'.1.1.2.1, hB'.2.2.2.2.2.2.2.2.1, hD4'.1.1.1.2.1, by have := hB'.1; omega, fun i hi => ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((hi | hi) | hi) | hi | hi
    · exact h.1.1.2.1 i hi
    · exact h.1.2.1 i hi
    · exact h.1.2.2.2.1 i hi
    · rw [hi]; exact hD4'.2.1
    · rw [hi]; have := hB'.2.2.2.2.2.2.2.2.2.2; have := hB'.2.2.2.2.1; omega
  refine tri_conseq E (tri_grows E (SpGrows.grows_mux ..) _ (fun _ _ _ _ _ _ h => h : Mono fun _ _ => WLane E rid fd la))
    (fun n e h => ?_) fun _ _ _ h => h
  obtain ⟨⟨hD6', hFin⟩, hcall⟩ := h
  have hB' := hD6B _ _ hD6'
  have hD4' := hD6'.1.1
  have hD1' := hD4'.1.1.1
  refine ⟨fun hlt => ?_, hFin⟩
  have hmb : (E.w more).getLsbD 0 = true := by
    rw [hD4'.1.1.2.2, PanZk.Zkvm.TransparentReplay.maskOf_bit]; exact decide_eq_true hlt
  have hc := hcall hmb
  have hB1' := hD1'.1.1.1.1.1.1.1
  have hcs : (zfn.flatten ++ wfnw ++ accnw ++ [bn, 2 + (5 * fd.wv + 11)]).map E.w =
      ((List.range fd.wv).flatMap fun t => limbs (frob 8 (carriedExt E (5 * t)))) ++
      limbs (frob 8 (carriedExt E (5 * fd.wv))) ++ limbs (wV E fd) ++
      [bNext (E.w (2 + (5 * fd.wv + 10))), E.w (2 + (5 * fd.wv + 11))] := by
    rw [List.map_append, List.map_append, List.map_append, List.map_flatten, hD6'.1.2.2, hD6'.2.2.1, hD6'.2.2.2.2,
      TransparentOpeningField.map_eq_range zf (fun x => limbs (frob 8 (E.x x))) _ fd.wv hB1'.2.1
        (fun t ht => by rw [hB1'.2.2.2 t ht]), List.map_cons, List.map_cons, List.map_nil, hD4'.2.2, hB'.2.2.1]
    rfl
  rw [hB'.2.2.2.2.2.2.2.2.2.1, hD1'.2.2, hcs] at hc
  exact hc

#assert_std_axioms tri_wProg

/-! ## The weight chain's sum -/

/-- Term `i`'s product on the claim's coordinates `zs` and weight `w`:
`w^(2^i) Π_{t < wv} (1 + r'_t + z_t^(2^i))`. -/
def wQ (wv : Nat) (rp zs : Nat → BinExt320) (w : BinExt320) (i : Nat) : BinExt320 :=
  (List.range wv).foldl (fun p t => CommRingOps.mul p
    (CommRingOps.add (CommRingOps.add CommRingOps.one (rp t)) (Dsig.BinField.sqIter (zs t) i))) (Dsig.BinField.sqIter w i)

/-- The sum of the first `n` terms `sT (i mod 64) tT (i mod 5) wQ i`. -/
def gSum (α : BinExt320) (wv : Nat) (rp zs : Nat → BinExt320) (w : BinExt320) (n : Nat) : BinExt320 :=
  (List.range n).foldl (fun acc i => CommRingOps.add acc
    (CommRingOps.mul (CommRingOps.mul (sT α (i % 64)) (tT α (i % 5))) (wQ wv rp zs w i))) CommRingOps.zero

theorem gSum_succ (α : BinExt320) (wv : Nat) (rp zs : Nat → BinExt320) (w : BinExt320) (n : Nat) :
    gSum α wv rp zs w (n + 1) = CommRingOps.add (gSum α wv rp zs w n)
      (CommRingOps.mul (CommRingOps.mul (sT α (n % 64)) (tT α (n % 5))) (wQ wv rp zs w n)) := by
  unfold gSum
  rw [List.range_succ, List.foldl_append]
  rfl

/-- On the values raised to the `2^ip`, a lane's term `k` product is term `ip + k`'s. -/
theorem wP_sq (wv : Nat) (rp zs : Nat → BinExt320) (w : BinExt320) (ip k : Nat) :
    wP wv rp (fun t => Dsig.BinField.sqIter (zs t) ip) k (Dsig.BinField.sqIter w ip) = wQ wv rp zs w (ip + k) := by
  unfold wP wQ
  show List.foldl _ (Dsig.BinField.sqIter (Dsig.BinField.sqIter w ip) k) _ = _
  rw [Dsig.BinField.BinExt320.sqIter_add]
  congr 1
  funext p t
  show CommRingOps.mul p (CommRingOps.add _ (Dsig.BinField.sqIter (Dsig.BinField.sqIter (zs t) ip) k)) = _
  rw [Dsig.BinField.BinExt320.sqIter_add]

/-- **A lane's sum is the chain's sum so far**: from the values raised to the `2^ip` and the sum of
the first `ip` terms, a lane's first `m` terms make the sum of the first `ip + m`. -/
theorem wSum_eq (α : BinExt320) (wv : Nat) (rp zs : Nat → BinExt320) (w : BinExt320) (ip : Nat) :
    ∀ m, wSum α wv rp (fun t => Dsig.BinField.sqIter (zs t) ip) (Dsig.BinField.sqIter w ip) (gSum α wv rp zs w ip) ip m =
      gSum α wv rp zs w (ip + m)
  | 0 => by unfold wSum; rw [List.range_zero, List.foldl_nil, Nat.add_zero]
  | m + 1 => by
    rw [wSum_succ, wSum_eq α wv rp zs w ip m, wP_sq, ← Nat.add_assoc, gSum_succ]

#assert_std_axioms gSum_succ wP_sq wSum_eq

/-! ## Along the chain -/

/-- The field value of the words `o .. o + 4` of a list. -/
def cExt (cs : List (BitVec 64)) (o : Nat) : BinExt320 := ofW ((List.range 5).map fun j => cs.getD (o + j) 0#64)

theorem carriedExt_cExt (E : Env) (o : Nat) (cs : List (BitVec 64))
    (h : ∀ k < 5, E.w (2 + (o + k)) = cs.getD (o + k) 0#64) : carriedExt E o = cExt cs o := by
  unfold carriedExt cExt
  rw [List.map_congr_left fun k hk => h k (List.mem_range.mp hk)]

theorem map_range5_limbs (x : BinExt320) : (List.range 5).map (fun j => (limbs x).getD j 0#64) = limbs x := by
  apply List.ext_getElem (by simp [PanZk.Zkvm.TransparentOpeningFe.limbs_length])
  intro k h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Words `o .. o + 4` that are a field value's limbs make the field value. -/
theorem cExt_of (cs : List (BitVec 64)) (o : Nat) (x : BinExt320)
    (h : ∀ j < 5, cs.getD (o + j) 0#64 = (limbs x).getD j 0#64) : cExt cs o = x := by
  unfold cExt
  rw [List.map_congr_left fun j hj => h j (List.mem_range.mp hj), map_range5_limbs]
  simpa using PanZk.Zkvm.TransparentOpeningFe.ofW_limbs x []

theorem cExt_congr (cs cs' : List (BitVec 64)) (o : Nat)
    (h : ∀ j < 5, cs.getD (o + j) 0#64 = cs'.getD (o + j) 0#64) : cExt cs o = cExt cs' o := by
  unfold cExt
  rw [List.map_congr_left fun j hj => h j (List.mem_range.mp hj)]

theorem cExt_flatMap (Y : Nat → BinExt320) (n t : Nat) (ht : t < n) :
    cExt ((List.range n).flatMap fun t => limbs (Y t)) (5 * t) = Y t :=
  cExt_of _ _ _ fun j hj => TransparentOpeningField.getD_flatMap_range _ 5
    (fun _ => PanZk.Zkvm.TransparentOpeningFe.limbs_length _) _ n t j ht hj

/-- The words a lane passes the next one: the carried values from word `n`, the sum, the term
counter and the codeword cell. -/
theorem wCarry_getD (A : List (BitVec 64)) (x y : BinExt320) (bn p : BitVec 64) (n : Nat) (hA : A.length = n) :
    (A ++ limbs x ++ limbs y ++ [bn, p]).getD (n + 10) 0#64 = bn ∧
    (A ++ limbs x ++ limbs y ++ [bn, p]).getD (n + 11) 0#64 = p ∧
    cExt (A ++ limbs x ++ limbs y ++ [bn, p]) n = x ∧ cExt (A ++ limbs x ++ limbs y ++ [bn, p]) (n + 5) = y ∧
    ∀ o, o + 5 ≤ n → cExt (A ++ limbs x ++ limbs y ++ [bn, p]) o = cExt A o := by
  have l5 := PanZk.Zkvm.TransparentOpeningFe.limbs_length
  have h1 : (A ++ limbs x).length = n + 5 := by simp [hA, l5]
  have h2 : (A ++ limbs x ++ limbs y).length = n + 10 := by simp [hA, l5]
  refine ⟨?_, ?_, cExt_of _ _ _ fun j hj => ?_, cExt_of _ _ _ fun j hj => ?_,
    fun o ho => cExt_congr _ _ _ fun j hj => ?_⟩
  · rw [getD_append_ge _ _ _ _ (by omega), h2, Nat.sub_self]; rfl
  · rw [getD_append_ge _ _ _ _ (by omega), h2, show n + 11 - (n + 10) = 1 by omega]; rfl
  · rw [getD_append_lt _ _ _ _ (by omega), getD_append_lt _ _ _ _ (by omega), getD_append_ge _ _ _ _ (by omega), hA,
      Nat.add_sub_cancel_left]
  · rw [getD_append_lt _ _ _ _ (by omega), getD_append_ge _ _ _ _ (by omega), h1,
      show n + 5 + j - (n + 5) = j by omega]
  · rw [getD_append_lt _ _ _ _ (by omega), getD_append_lt _ _ _ _ (by omega), getD_append_lt _ _ _ _ (by omega)]

theorem bNext_toNat (b : BitVec 64) (ip : Nat) (hb : b.toNat = ip % 5) : (bNext b).toNat = (ip + 8) % 5 := by
  have hb5 : b.toNat < 5 := by omega
  have h3 : (b + 3#64).toNat = b.toNat + 3 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold bNext
  split
  · rw [h3]; omega
  · rename_i h
    rw [BitVec.toNat_sub, h3, BitVec.toNat_ofNat]
    rw [h3] at h
    omega

theorem wP_congr (wv : Nat) (rp zf zf' : Nat → BinExt320) (k : Nat) (wf : BinExt320)
    (h : ∀ t < wv, zf t = zf' t) : wP wv rp zf k wf = wP wv rp zf' k wf := by
  induction wv with
  | zero => rfl
  | succ n ih => rw [wP_succ, wP_succ, ih fun t ht => h t (by omega), h n (by omega)]

theorem wSum_congr (α : BinExt320) (wv : Nat) (rp zf zf' : Nat → BinExt320) (wf acc : BinExt320) (ip : Nat)
    (h : ∀ t < wv, zf t = zf' t) (m : Nat) : wSum α wv rp zf wf acc ip m = wSum α wv rp zf' wf acc ip m := by
  induction m with
  | zero => unfold wSum; rw [List.range_zero, List.foldl_nil, List.foldl_nil]
  | succ m ih => rw [wSum_succ, wSum_succ, ih, wP_congr wv rp zf zf' m wf h]

/-- `x^(2^ip)` raised to the `2^8` is `x^(2^(ip + 8))`. -/
theorem frob8_sq (x : BinExt320) (ip : Nat) : frob 8 (Dsig.BinField.sqIter x ip) = Dsig.BinField.sqIter x (ip + 8) :=
  Dsig.BinField.BinExt320.sqIter_add x ip 8

#assert_std_axioms carriedExt_cExt map_range5_limbs cExt_of cExt_congr cExt_flatMap wCarry_getD bNext_toNat wP_congr
  wSum_congr frob8_sq

attribute [local irreducible] SP.regionC

set_option maxHeartbeats 2000000 in
/-- **The weight chain.** In a book whose sources with the id `rid` are the weight region, with the
Frobenius tables at the codeword cell `p0` (`FrobAt`): a status-`0` record of it whose first term
`ip` is a multiple of `8` below `320`, whose term counter is `ip mod 5`, whose codeword cell is `p0`
and whose carried values are, for some coordinates `zs` and weight `w`, the coordinates and the
weight raised to the `2^ip` and the sum of the first `ip` terms (`gSum`), has the advice value at
`p0 + la.w + 3 ci` (`ci` its claim) equal to the sum of all `320` terms. -/
theorem w_chain (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (rid : Nat) (fd : FdShape) (la : AdvLay)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 rid → src = wSrc rid fd la {})
    (p0 : BitVec 64) (hfrob : FrobAt heap p0 la (extW (heapStream heap 0#64) fd.alpha))
    (zs : Nat → BinExt320) (w : BinExt320) :
    ∀ r : SRec, BookSem b heap sponge r → r.region = BitVec.ofNat 64 rid → r.status = 0#64 →
      r.arg0.toNat % 8 = 0 → r.arg0.toNat < 320 →
      (r.carry.getD (5 * fd.wv + 10) 0#64).toNat = r.arg0.toNat % 5 → r.carry.getD (5 * fd.wv + 11) 0#64 = p0 →
      (∀ t < fd.wv, cExt r.carry (5 * t) = Dsig.BinField.sqIter (zs t) r.arg0.toNat) →
      cExt r.carry (5 * fd.wv) = Dsig.BinField.sqIter w r.arg0.toNat →
      cExt r.carry (5 * fd.wv + 5) = gSum (extW (heapStream heap 0#64) fd.alpha) fd.wv
        (fun t => extW (heapStream heap 0#64) (fd.rp t)) zs w r.arg0.toNat →
      advVal heap (p0 + BitVec.ofNat 64 la.w + BitVec.ofNat 64 (3 * r.arg1.toNat)) =
        gSum (extW (heapStream heap 0#64) fd.alpha) fd.wv (fun t => extW (heapStream heap 0#64) (fd.rp t)) zs w 320 := by
  refine region_ind b heap sponge rid "binpcs_wsum" 1 (5 * fd.wv + 12) (wProg rid fd la {})
    (fun src hs hid => (hsrc src hs hid).trans (wSrc_eq _ _ _ _)) _ ?_
  intro r hreg hst hcl E hE1 hE2 hlog hder hIH htri h8 h320 hb hp hz hwf hacc
  let Hin : Prop := ∀ i < 2 + (5 * fd.wv + 12), E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64
  have hcin : Hin → ∀ k < 5 * fd.wv + 12, E.w (2 + k) = r.carry.getD k 0#64 := fun hin k hk => by
    rw [hin (2 + k) (by omega), getD_append_ge _ _ _ _ (by simp)]
    simp
  obtain ⟨_, _, _, ⟨hlane, hin⟩, -⟩ := htri (fun n _ => (14 + 5 * fd.wv ≤ n ∧ E.w 0 = r.arg0 ∧
      E.w (2 + (5 * fd.wv + 10)) = r.carry.getD (5 * fd.wv + 10) 0#64 ∧ E.w (2 + (5 * fd.wv + 11)) = p0) ∧ Hin)
    (fun _ _ _ => WLane E rid fd la ∧ Hin)
    (tri_frame E (tri_wProg E rid fd la r.arg0 (r.carry.getD (5 * fd.wv + 10) 0#64) p0 h8 h320 hb
      (by rw [hE1]; exact hfrob)) (fun _ _ => Hin) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨⟨by omega, hin 0 (by omega), hcin hin _ (by omega), by rw [hcin hin _ (by omega)]; exact hp⟩, hin⟩
  have hc := hcin hin
  have h0 : E.w 0 = r.arg0 := hin 0 (by omega)
  have h1 : E.w 1 = r.arg1 := hin 1 (by omega)
  have hce : ∀ o, o + 5 ≤ 5 * fd.wv + 12 → carriedExt E o = cExt r.carry o := fun o ho =>
    carriedExt_cExt E o _ fun k hk => hc (o + k) (by omega)
  have hzf : ∀ t < fd.wv, carriedExt E (5 * t) = Dsig.BinField.sqIter (zs t) r.arg0.toNat := fun t ht => by
    rw [hce _ (by omega), hz t ht]
  have hwf' : carriedExt E (5 * fd.wv) = Dsig.BinField.sqIter w r.arg0.toNat := by rw [hce _ (by omega), hwf]
  have hacc' : carriedExt E (5 * fd.wv + 5) = gSum (extW (heapStream heap 0#64) fd.alpha) fd.wv
      (fun t => extW (heapStream heap 0#64) (fd.rp t)) zs w r.arg0.toNat := by rw [hce _ (by omega), hacc]
  have hV : wV E fd = gSum (extW (heapStream heap 0#64) fd.alpha) fd.wv
      (fun t => extW (heapStream heap 0#64) (fd.rp t)) zs w (r.arg0.toNat + 8) := by
    unfold wV
    rw [h0, hE1, hwf', hacc', wSum_congr _ _ _ (fun t => carriedExt E (5 * t))
      (fun t => Dsig.BinField.sqIter (zs t) r.arg0.toNat) _ _ _ hzf, wSum_eq]
  have h8n : (r.arg0 + BitVec.ofNat 64 8).toNat = r.arg0.toNat + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨hnext, hlast⟩ := hlane
  rw [h0] at hnext hlast
  rw [← h1]
  by_cases hlt : r.arg0.toNat + 8 < 320
  · obtain ⟨f, rep, hmem, hst0⟩ := hnext (by rw [h8n]; exact hlt)
    have hres := hIH _ _ _ _ _ _ hmem rfl hst0
    dsimp only at hres
    have hA : ((List.range fd.wv).flatMap fun t => limbs (frob 8 (carriedExt E (5 * t)))).length = 5 * fd.wv :=
      TransparentOpeningField.length_flatMap_range _ 5 (fun _ => PanZk.Zkvm.TransparentOpeningFe.limbs_length _) _
    obtain ⟨g10, g11, gw, gacc, gz⟩ := wCarry_getD _ (frob 8 (carriedExt E (5 * fd.wv))) (wV E fd)
      (bNext (E.w (2 + (5 * fd.wv + 10)))) (E.w (2 + (5 * fd.wv + 11))) _ hA
    rw [h8n] at hres
    refine hres (by omega) hlt ?_ ?_ (fun t ht => ?_) ?_ ?_
    · rw [g10, hc _ (by omega)]
      exact bNext_toNat _ _ hb
    · rw [g11, hc _ (by omega), hp]
    · rw [gz _ (by omega), cExt_flatMap _ _ _ ht, hzf t ht, frob8_sq]
    · rw [gw, hwf', frob8_sq]
    · rw [gacc, hV]
  · have := hlast (by rw [h8n]; exact hlt)
    rw [hc _ (by omega), hp, hE1, hV, show r.arg0.toNat + 8 = 320 by omega] at this
    exact this

#assert_std_axioms w_chain

/-! ## The chain's first lane -/

/-- The `Grows` goals of the claims region's steps. -/
local macro "grows_cols" : tactic => `(tactic| (grows; all_goals first
  | with_reducible exact PanZk.Zkvm.TransparentOpeningField.addC_grows ..
  | with_reducible exact PanZk.Zkvm.TransparentOpeningField.readVal_grows ..
  | with_reducible exact PanZk.Zkvm.TransparentOpeningField.valBad_grows ..
  | with_reducible exact PanZk.Zkvm.TransparentOpeningField.arenaWordsDyn_grows ..
  | with_reducible exact PanZk.Zkvm.TransparentOpeningField.mleSP_grows ..
  | with_reducible exact PanZk.Zkvm.TransparentOpeningField.extNonZero_grows ..
  | with_reducible exact PanZk.Zkvm.TransparentOpeningField.idx3_grows ..
  | with_reducible exact PanZk.Zkvm.TransparentOpeningField.streamExt_grows ..
  | with_reducible exact PanZk.Zkvm.SpGrows.orAll_grows ..
  | with_reducible exact PanZk.Zkvm.TransparentOpeningField.grows_callNext ..))

set_option maxHeartbeats 4000000 in
/-- **The claims region starts the weight chain.** A run of `colsProg` on the point at word `tP`
(carried word `0`), the field shape's first point there, calls the weight region `wId` on term `0`
and its claim `E.w 0`, carrying the point's coordinates after the sixth (words `tP + 30 ..`), its
weight (carried words `2 .. 6`), the zero sum, term counter `0` and the codeword cell (carried word
`7`). -/
theorem tri_colsW (E : Env) (rid wId : Nat) (fd : FdShape) (la : AdvLay) (tP : Nat)
    (hP : tP < 2 ^ 64) (hpp : fd.points.headD 0 = tP) :
    Tri E (fun n _ => E.w 2 = BitVec.ofNat 64 tP ∧ 10 ≤ n) (colsProg rid wId fd la {})
      (fun _ _ _ => Called E (BitVec.ofNat 64 wId) 0#64 (E.w 0)
        (((List.range (5 * fd.bitVars - 30)).map fun j => heapStream E.heap 0#64 (tP + 30 + j)) ++
          [E.w 4, E.w 5, E.w 6, E.w 7, E.w 8, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, E.w 9])) := by
  unfold colsProg
  refine tri_bind E (tri_const E _ 1#64) fun one => ?_
  refine tri_bind E (tri_const E _ 0#64) fun z => ?_
  let B : Nat → Nat → Prop := fun n _ => 10 ≤ n ∧ one < n ∧ E.w one = 1#64 ∧ z < n ∧ E.w z = 0#64 ∧
    E.w 2 = BitVec.ofNat 64 tP ∧ one < z
  have hB : Mono B := fun _ _ _ _ h _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨by omega, by omega, h3, by omega, h5, h6, h7⟩
  refine tri_conseq E (P := B) ?_ (fun n e ⟨⟨⟨h2, h10⟩, h1, hw1⟩, h2', hw2⟩ =>
    ⟨by omega, by omega, hw1, by omega, hw2, h2, by omega⟩) fun _ _ _ h => h
  refine tri_seq E (SpGrows.grows_const _) hB fun selfId => ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_pure_bind E ?_
  refine tri_bind E (tri_carryOff E B 2 (List.range 5)) fun epw => ?_
  let B2 : Nat → Nat → Prop := fun n e => B n e ∧ epw = (List.range 5).map fun k => 2 + (2 + k)
  have hB2 : Mono B2 := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hB n e n' e' hn he h1, h2⟩
  refine tri_pure_bind E ?_
  refine tri_seq E (SpGrows.grows_extFromWords _) hB2 fun ep => ?_
  refine tri_seq E (TransparentOpeningField.streamExt_grows ..) hB2 fun eta => ?_
  dsimp only
  -- the point's words
  refine tri_bind E (tri_conseq E (tri_frame E (tri_assume E ((E.w one).getLsbD 0 = true ∧ E.w 2 = BitVec.ofNat 64 tP)
    (TransparentOpeningField.arenaWordsDyn_grows ..) fun ⟨hen, h2⟩ =>
      tri_arenaWordsDyn E one (2 + 0) (5 * fd.bitVars) tP _ hen h2 hP
      (by split <;> simp only [hpp, or_true, true_or])) _ hB2)
    (fun n e h => ⟨⟨⟨by rw [h.1.2.2.1]; rfl, h.1.2.2.2.2.2.1⟩, h.1.2.1, by have := h.1.1; omega⟩, h⟩)
    fun _ _ _ h => h) fun zw => ?_
  let F : Nat → Nat → Prop := fun n e => (zw.length = 5 * fd.bitVars ∧ (∀ x ∈ zw, x < n) ∧
      ∀ j < 5 * fd.bitVars, E.w (zw.getD j 0) = heapStream E.heap 0#64 (tP + j)) ∧ B2 n e
  have hF : Mono F := fun n e n' e' hn he ⟨⟨h1, h2, h3⟩, h4⟩ =>
    ⟨⟨h1, fun x hx => by have := h2 x hx; omega, h3⟩, hB2 n e n' e' hn he h4⟩
  -- the column check and the comb table
  refine tri_seq E (by grows_cols) hF fun zs => ?_
  refine tri_seq E (by grows_cols) hF fun pV => ?_
  refine tri_seq E (by grows_cols) hF fun vw => ?_
  refine tri_seq E (by grows_cols) hF fun v => ?_
  refine tri_seq E (by grows_cols) hF fun lw => ?_
  refine tri_seq E (by grows_cols) hF fun le => ?_
  refine tri_seq E (by grows_cols) hF fun d => ?_
  refine tri_seq E (by grows_cols) hF fun dv => ?_
  refine tri_seq E (by grows_cols) hF fun badC => ?_
  refine tri_seq E (by grows_cols) hF fun cb => ?_
  refine tri_seq E (by grows_cols) hF fun i64 => ?_
  refine tri_seq E (by grows_cols) hF fun cur => ?_
  refine tri_seq E (by grows_cols) hF fun notFirst => ?_
  refine tri_seq E (by grows_cols) hF fun prev => ?_
  refine tri_seq E (by grows_cols) hF fun badP => ?_
  -- the call
  refine tri_bind E (tri_const E F _) fun wId' => ?_
  let G : Nat → Nat → Prop := fun n e => F n e ∧ wId' < n ∧ E.w wId' = BitVec.ofNat 64 wId
  have hG : Mono G := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hF n e n' e' hn he h1, by omega, h3⟩
  refine tri_bind E (tri_conseq E (tri_called E G hG _ _ _ _ _) (fun n e ⟨hFn, hn, hw⟩ => ?_)
    fun _ _ _ h => h) fun _ => ?_
  · have hF' := hF wId' e n e (by omega) (Nat.le_refl _) hFn
    obtain ⟨⟨_, hzn, _⟩, ⟨h10, h1n, h1w, hz, _, _, _⟩, hepw⟩ := id hF'
    refine ⟨⟨hF', by omega, hw⟩, h1n, by omega, hz, by omega, fun i hi => ?_, by rw [h1w]; rfl⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (hi | hi) | hi
    · exact hzn i (List.mem_of_mem_drop hi)
    · rw [hepw] at hi
      simp only [List.mem_map, List.mem_range] at hi
      obtain ⟨k, hk, rfl⟩ := hi
      omega
    · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine tri_conseq E (tri_grows E (by grows_cols)
    (fun _ _ => Called E (BitVec.ofNat 64 wId) 0#64 (E.w 0)
      (((List.range (5 * fd.bitVars - 30)).map fun j => heapStream E.heap 0#64 (tP + 30 + j)) ++
        [E.w 4, E.w 5, E.w 6, E.w 7, E.w 8, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, E.w 9]))
    fun _ _ _ _ _ _ h => h) (fun n e h => ?_) fun _ _ _ h => h
  obtain ⟨⟨⟨⟨hzl, _, hzw⟩, ⟨_, _, _, _, hzv, _, _⟩, hepw⟩, _, hw'⟩, hcall⟩ := h
  have hd : (zw.drop 30).map E.w =
      (List.range (5 * fd.bitVars - 30)).map fun j => heapStream E.heap 0#64 (tP + 30 + j) := by
    apply List.ext_getElem (by simp [hzl])
    intro k h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
    have := hzw (30 + k) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    rw [this, Nat.add_assoc]
  rw [List.map_append, List.map_append, hd, hepw] at hcall
  simp only [List.map_cons, List.map_nil, hzv, hw'] at hcall
  rw [List.append_assoc] at hcall
  exact hcall

#assert_std_axioms tri_colsW

/-! ## The chain's sum is the model's `W` -/

open Dsig.Spine.BinPcsVerifyEval (cAt_eq frobEval_eq prodT foldl_prodT)
open Dsig.Spine.BinPcsVerify (wEvalOf frobEval frobCoeffs powersAlpha)

theorem gSum_rsum (α : BinExt320) (wv : Nat) (rp zs : Nat → BinExt320) (w : BinExt320) (n : Nat) :
    gSum α wv rp zs w n = rsum n fun i =>
      CommRingOps.mul (CommRingOps.mul (sT α (i % 64)) (tT α (i % 5))) (wQ wv rp zs w i) := by
  induction n with
  | zero => unfold gSum; rw [List.range_zero, List.foldl_nil]; rfl
  | succ n ih => rw [gSum_succ, ih]; rfl

/-- Term `i`'s product is `w^(2^i)` times `Π_t (1 + r'_t + z_t^(2^i))` (`prodT`). -/
theorem wQ_prodT (wv : Nat) (rp zs : Nat → BinExt320) (w : BinExt320) (i : Nat) :
    wQ wv rp zs w i = CommRingOps.mul (Dsig.BinField.sqIter w i)
      (prodT ((List.range wv).map fun t => CommRingOps.add CommRingOps.one (rp t))
        ((List.range wv).map fun t => Dsig.BinField.sqIter (zs t) i)) := by
  rw [← foldl_prodT (fun p (oz : BinExt320 × BinExt320) => CommRingOps.mul p (CommRingOps.add oz.1 oz.2))
    (fun _ _ _ => rfl), List.zip_map', List.foldl_map]
  rfl

/-- **The sum of the `320` terms is `wEvalOf`** of one claim whose coordinates after the sixth are
`zs` (`frobEval_eq`, `cAt_eq`). -/
theorem wEvalOf_gSum (α η : BinExt320) (wv : Nat) (rpf zs : Nat → BinExt320) (cl : List BinExt320 × BinExt320)
    (hcl : cl.1.drop 6 = (List.range wv).map zs) :
    wEvalOf [cl] η α ((List.range wv).map rpf) = gSum α wv rpf zs CommRingOps.one 320 := by
  show CommRingOps.add CommRingOps.zero
    (frobEval (frobCoeffs (powersAlpha α)) ((List.range wv).map rpf) (cl.1.drop 6) CommRingOps.one) = _
  rw [LawfulCommRing.zero_add, frobEval_eq, gSum_rsum, hcl]
  refine rsum_congr' 320 fun i _ => ?_
  rw [cAt_eq, wQ_prodT, List.map_map, List.map_map, LawfulCommRing.mul_comm (tT α (i % 5))]
  rfl

theorem cExt_append_ge (A B : List (BitVec 64)) (o : Nat) (h : A.length ≤ o) :
    cExt (A ++ B) o = cExt B (o - A.length) := by
  unfold cExt
  congr 1
  apply List.map_congr_left
  intro j _
  rw [getD_append_ge _ _ _ _ (by omega)]
  congr 1
  omega

/-- The weight chain's first record: the point's coordinates after the sixth, the weight `1`, the
zero sum, counter `0` and the codeword cell. -/
theorem wStart (W : Nat → BitVec 64) (tP wv : Nat) (p : BitVec 64) (cs : List (BitVec 64))
    (hcs : cs = ((List.range (5 * wv)).map fun j => W (tP + 30 + j)) ++
      [1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, p]) :
    cs.getD (5 * wv + 10) 0#64 = 0#64 ∧ cs.getD (5 * wv + 11) 0#64 = p ∧
      (∀ t < wv, cExt cs (5 * t) = extW W (tP + 5 * (6 + t))) ∧ cExt cs (5 * wv) = CommRingOps.one ∧
      cExt cs (5 * wv + 5) = CommRingOps.zero := by
  have hl : ((List.range (5 * wv)).map fun j => W (tP + 30 + j)).length = 5 * wv := by simp
  subst hcs
  refine ⟨?_, ?_, fun t ht => ?_, ?_, ?_⟩
  · rw [getD_append_ge _ _ _ _ (by omega), hl, show 5 * wv + 10 - 5 * wv = 10 by omega]; rfl
  · rw [getD_append_ge _ _ _ _ (by omega), hl, show 5 * wv + 11 - 5 * wv = 11 by omega]; rfl
  · unfold cExt
    rw [List.map_congr_left (g := fun j => W (tP + 5 * (6 + t) + j)) fun j hj => by
      have hj := List.mem_range.mp hj
      rw [getD_append_lt _ _ _ _ (by omega), PanZk.Zkvm.TransparentReplay.getD_map_range _ _ _ _ (by omega)]
      congr 1
      omega]
    rfl
  · rw [cExt_append_ge _ _ _ (by omega), hl, Nat.sub_self]
    show BinExt320.ofWords 1 0 0 0 0 = CommRingOps.one
    decide
  · rw [cExt_append_ge _ _ _ (by omega), hl, show 5 * wv + 5 - 5 * wv = 5 by omega]
    show BinExt320.ofWords 0 0 0 0 0 = CommRingOps.zero
    decide

#assert_std_axioms gSum_rsum wQ_prodT wEvalOf_gSum cExt_append_ge wStart

/-! ## `W` from the derivation -/

open PanZk.Zkvm.TransparentOpening (openingPlan claimWord bindProg bindPairs stateWord rootWord openingBook)
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentOpeningSound (arenaProof coinsAt pfcOf advLay claimAt)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

/-- The opening's source after its stage regions and 3 field regions is `wSrc`. -/
theorem openingBook_w (r : Row) (desc : List Nat) (o : Nat) :
    (openingBook r desc o).srcs[3 + 2 * r.folds.length + 3]? = some (wSrc
      (o + 3 + 2 * r.folds.length + 3) (fdShape r (openingPlan r))
      ⟨2 ^ ((fcShape r (openingPlan r)).fv + (fcShape r (openingPlan r)).lir), (fdShape r (openingPlan r)).K⟩ {}) := by
  unfold openingBook
  show (List.set _ 0 _)[_]? = _
  rw [List.getElem?_set_ne (by omega)]
  unfold SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  rw [List.getElem?_append_right (by
    rw [List.length_append, TransparentOpeningEntry.flatMap_two_length, List.length_zipIdx,
      TransparentOpeningEntry.qpStages_length]; simp)]
  rw [List.length_append, TransparentOpeningEntry.flatMap_two_length, List.length_zipIdx,
    TransparentOpeningEntry.qpStages_length]
  simp only [List.length_cons, List.length_nil,
    show 3 + 2 * r.folds.length + 3 - (0 + 1 + 1 + 1 + 2 * r.folds.length) = 3 by omega]
  rfl

/-- The opening's source after its stage regions and 4 field regions is `frobSrc`. -/
theorem openingBook_frob (r : Row) (desc : List Nat) (o : Nat) :
    (openingBook r desc o).srcs[3 + 2 * r.folds.length + 4]? = some (frobSrc
      (o + 3 + 2 * r.folds.length + 4) (fdShape r (openingPlan r))
      ⟨2 ^ ((fcShape r (openingPlan r)).fv + (fcShape r (openingPlan r)).lir), (fdShape r (openingPlan r)).K⟩ {}) := by
  unfold openingBook
  show (List.set _ 0 _)[_]? = _
  rw [List.getElem?_set_ne (by omega)]
  unfold SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  rw [List.getElem?_append_right (by
    rw [List.length_append, TransparentOpeningEntry.flatMap_two_length, List.length_zipIdx,
      TransparentOpeningEntry.qpStages_length]; simp)]
  rw [List.length_append, TransparentOpeningEntry.flatMap_two_length, List.length_zipIdx,
    TransparentOpeningEntry.qpStages_length]
  simp only [List.length_cons, List.length_nil,
    show 3 + 2 * r.folds.length + 4 - (0 + 1 + 1 + 1 + 2 * r.folds.length) = 4 by omega]
  rfl

/-- **A field region's sources, from the emitter's check**: the book's sources with the id of the
opening's source `3 + 2 · stages + j` are that source. -/
theorem opening_srcAt (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true) (j : Nat) (X : SemSrc)
    (hX : (openingBook r desc (4 + nRegions steps)).srcs[3 + 2 * r.folds.length + j]? = some X) :
    ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId =
      BitVec.ofNat 64 (4 + nRegions steps + 3 + 2 * r.folds.length + j) → src = X := by
  intro src hs hid
  obtain ⟨-, -, -, -, -, -, -, -, hoc, hsize, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc hsize
  obtain ⟨-, -, -, hids⟩ := TransparentOpeningEntry.openingChecked_facts _ _ _ _ hoc
  have hb := TransparentOpeningEntry.book_opening_at steps calls op (by rw [hop]; exact hids) (by rw [hop]; exact hsize)
  rw [List.getElem?_eq_some_iff] at hX
  obtain ⟨hlt, e⟩ := hX
  have := hb (3 + 2 * r.folds.length + j) (by rw [hop]; exact hlt) src hs
    (by rw [show 4 + nRegions steps + (3 + 2 * r.folds.length + j) = 4 + nRegions steps + 3 + 2 * r.folds.length + j
      by omega]; exact hid)
  rw [this]
  simp only [hop]
  exact e

#assert_std_axioms openingBook_w openingBook_frob opening_srcAt

set_option maxHeartbeats 2000000 in
/-- **The open lemma `w`, from the derivation**: the advice cell the sum-check's end reads as `W`
holds `wEvalOf` of the arena's claim at the coins. The Frobenius region's record on the header's
codeword cell derives with status `0` (`TransparentOpeningField.opening_fieldP`), so its run puts the
tables `sT`, `tT` of the coin `alpha` in the advice (`tri_frobProg`). The claims region's lane `0`
calls the weight region's first lane (`tri_colsW`) on the claim's coordinates after the sixth and
the weight `1` (`wStart`); along the chain (`w_chain`) the advice cell holds the sum of the `320`
terms, which is `wEvalOf` (`wEvalOf_gSum`), with the sum-check's coins the arena's
(`TransparentOpeningField.roundsAt_coins`). Hypotheses as `TransparentOpeningEntry.opening_chain`'s. -/
theorem obligations_w (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    advVal heap (pfcOf r heap + BitVec.ofNat 64 (advLay r).w) =
      wEvalOf [claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars] (coinsAt r (heapStream heap 0#64)).eta
        (coinsAt r (heapStream heap 0#64)).alpha ((coinsAt r (heapStream heap 0#64)).rs.map Prod.fst) := by
  let fd := fdShape r (openingPlan r)
  let W := heapStream heap 0#64
  obtain ⟨-, -, -, -, -, -, -, -, hoc, -, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc
  dsimp only at hoc
  obtain ⟨-, hwv, htf, -, hsc, hte⟩ := TransparentOpeningField.openingChecked_field _ _ _ _ hoc
  have haddr : claimWord r + 5 * r.bitVars + 5 < 2 ^ 64 ∧ ∀ o ∈ (openingPlan r).offsets.lanes, o + 320 < 2 ^ 64 :=
    (TransparentOpeningField.openingChecked_field _ _ _ _ hoc).1
  obtain ⟨-, -, hcrec, hfrec, -, -, -⟩ := TransparentOpeningField.opening_fieldP steps calls op r desc rootPos
    claimOff hop hchk heap r0 hder hreg hsel hstatus
  -- the Frobenius tables
  obtain ⟨ff, fret, ffuel, hfrec⟩ := hfrec
  have hfsrc := opening_srcAt steps calls op r desc rootPos claimOff hop hchk 4 _ (openingBook_frob r desc _)
  obtain ⟨-, Ef, hEf, -, -, -, htrif⟩ := region_tri _ heap _ _ "binpcs_frob" 1 0 _
    (fun src hs hid => (hfsrc src hs hid).trans (frobSrc_eq _ _ _ _)) _ hfrec rfl rfl
  let Hf : Prop := ∀ i < 2 + 0, Ef.w i = ([pfcOf r heap, 0#64] ++ []).getD i 0#64
  obtain ⟨_, _, _, ⟨hfrob, hfin⟩, -⟩ := htrif _ (fun _ _ _ => _ ∧ Hf)
    (tri_frame Ef (tri_frobProg Ef fd (advLay r)) (fun _ _ => Hf) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨Nat.le_refl _, hin⟩
  have hf0 : Ef.w 0 = pfcOf r heap := hfin 0 (by omega)
  rw [hf0, hEf] at hfrob
  -- the claims region's lane `0` and the chain's first record
  obtain ⟨hcsrc, -⟩ := TransparentOpeningEntry.opening_cols steps calls op r desc rootPos claimOff hop hchk heap r0
    hder hreg hsel hstatus
  obtain ⟨cf, cret, cfuel, hcrec⟩ := hcrec
  obtain ⟨-, -, hsh, -⟩ := TransparentOpeningEntry.opening_chain steps calls op r desc rootPos claimOff hop hchk heap r0
    hder hreg hsel hstatus
  have hne : (openingPlan r).offsets.lanes ≠ [] := by
    intro h
    simp [TransparentOpening.shapeChecked, h] at hsh
  obtain ⟨hpp, -⟩ := TransparentOpeningField.fdShape_points r hne
  obtain ⟨-, Ec, hEc, -, -, hcalls, htric⟩ := region_tri _ heap _ _ "binpcs_claims" 1 8 _ hcsrc _ hcrec rfl rfl
  let Hc : Prop := ∀ i < 2 + 8, Ec.w i = ([0#64, BitVec.ofNat 64 fd.K] ++
    [BitVec.ofNat 64 (fd.points.headD 0), BitVec.ofNat 64 (fd.lanes.headD 0), 1#64, 0#64, 0#64, 0#64, 0#64,
      pfcOf r heap]).getD i 0#64
  obtain ⟨_, _, _, ⟨hcall, hcin⟩, -⟩ := htric _ (fun _ _ _ => _ ∧ Hc)
    (tri_frame Ec (tri_colsW Ec _ _ _ _ (claimWord r) (by have := haddr.1; omega) hpp)
      (fun _ _ => Hc) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨⟨by rw [hin 2 (by omega), ← hpp]; rfl, Nat.le_refl _⟩, hin⟩
  obtain ⟨wf, rep, hmem, hst⟩ := hcall
  have hwrec := hcalls _ _ _ _ _ _ hmem
  have hc0 : Ec.w 0 = 0#64 := hcin 0 (by omega)
  have hc4 : Ec.w 4 = 1#64 := hcin 4 (by omega)
  have hc5 : Ec.w 5 = 0#64 := hcin 5 (by omega)
  have hc6 : Ec.w 6 = 0#64 := hcin 6 (by omega)
  have hc7 : Ec.w 7 = 0#64 := hcin 7 (by omega)
  have hc8 : Ec.w 8 = 0#64 := hcin 8 (by omega)
  have hc9 : Ec.w 9 = pfcOf r heap := hcin 9 (by omega)
  have hbv : 5 * fd.bitVars - 30 = 5 * fd.wv := by
    show 5 * r.bitVars - 30 = 5 * (r.bitVars - 6)
    omega
  rw [hc0, hc4, hc5, hc6, hc7, hc8, hc9, hEc, hbv] at hwrec
  -- along the chain
  obtain ⟨g10, g11, gz, gw, gacc⟩ := wStart W (claimWord r) fd.wv (pfcOf r heap) _ rfl
  have hwsrc := opening_srcAt steps calls op r desc rootPos claimOff hop hchk 3 _ (openingBook_w r desc _)
  have hchain := w_chain _ heap _ _ fd (advLay r) hwsrc (pfcOf r heap) hfrob
    (fun t => extW W (claimWord r + 5 * (6 + t))) CommRingOps.one _ hwrec rfl hst rfl (by show (0#64 : BitVec 64).toNat < 320; decide)
    (by rw [g10]; rfl) g11 (fun t ht => gz t ht) gw gacc
  dsimp only at hchain
  rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, BitVec.add_zero] at hchain
  -- the model
  obtain ⟨hrsl, hrs⟩ := TransparentOpeningField.roundsAt_coins r heap htf hwv hsc hte
  have hrp : (coinsAt r W).rs.map Prod.fst = (List.range fd.wv).map fun t => extW W (fd.rp t) := by
    apply List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range]; exact hrsl)
    intro k h1 h2
    simp only [List.length_map, List.length_range] at h1 h2
    have := (hrs k h2).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
    simp only [List.getElem_map, List.getElem_range]
    exact this
  have hcl : (claimAt W (claimWord r) 5 r.bitVars).1.drop 6 =
      (List.range fd.wv).map fun t => extW W (claimWord r + 5 * (6 + t)) := by
    apply List.ext_getElem (by simp [claimAt]; rfl)
    intro k h1 h2
    simp [claimAt]
  rw [hchain, hrp, TransparentOpeningSig.coinsAt_alpha, wEvalOf_gSum _ _ _ _ _ _ hcl]

#assert_std_axioms obligations_w

end PanZk.Zkvm.TransparentOpeningW
